"""Typer CLI for the Errata Lean 4 planted-misformalization benchmark."""
from __future__ import annotations

from pathlib import Path
from typing import Annotated

import typer
from pydantic import TypeAdapter

from .models import (
    EditCategory,
    EditSource,
    ListedEdit,
    ReviewFormat,
    ReviewScope,
    SandboxMode,
    SplitName,
    VersionSide,
)
from .review import (
    build_review_packet,
    render_interactive_html,
    render_packet_markdown,
    write_review_packet,
)
from .store import get_edit_detail, list_edits, resolve_data_dir, verify_dataset
from .workspace import checkout_edit, warmup_upstreams

app: typer.Typer = typer.Typer(
    name="errata",
    help="Errata: Seeded-mutation benchmark of 100 planted Lean 4 research-definition edits.",
    no_args_is_help=True,
)

DataDirOption = Annotated[
    Path | None,
    typer.Option("--data-dir", help="Override path to Errata dataset directory."),
]


@app.command("verify")
def cmd_verify(
    as_json: Annotated[
        bool,
        typer.Option("--json", help="Emit JSON verification report."),
    ] = False,
    data_dir: DataDirOption = None,
) -> None:
    """Verify SHA256SUMS, selection.json, sed mutations, witnesses, and reference suites."""
    report = verify_dataset(resolve_data_dir(data_dir))
    if as_json:
        print(report.model_dump_json(indent=2))
    else:
        status = "OK" if report.ok else "FAILED"
        print(f"Status:       {status}")
        print(f"Data dir:     {report.data_dir}")
        print(f"Selection:    {report.selection_sha256}")
        print(f"Checksums:    {report.checksum_files_checked}")
        print(f"Developments: {report.developments_checked}")
        print(f"Items:        {report.items_checked} ({report.sed_edits_verified} sed edits verified)")
        print(f"Witnesses:    {report.witnesses_checked}")
        print(f"Ref suites:   {report.reference_suites_checked}")
        for err in report.errors:
            print(f"ERROR: {err}")
    if not report.ok:
        raise typer.Exit(code=1)


@app.command("list")
def cmd_list(
    split: Annotated[
        SplitName | None,
        typer.Option("--split", "-s", help="Filter by split (calibration or evaluation)."),
    ] = None,
    development: Annotated[
        str | None,
        typer.Option("--development", "-d", help="Filter by development name."),
    ] = None,
    category: Annotated[
        EditCategory | None,
        typer.Option("--category", "-c", help="Filter by pre-audit category."),
    ] = None,
    source: Annotated[
        EditSource | None,
        typer.Option("--source", help="Filter by edit source (identity, hand, generated)."),
    ] = None,
    as_json: Annotated[
        bool,
        typer.Option("--json", help="Emit JSON array instead of a TSV table."),
    ] = False,
    data_dir: DataDirOption = None,
) -> None:
    """List Errata edits and unedited controls with upstream, toolchain, and category."""
    rows = list_edits(
        resolve_data_dir(data_dir),
        split=split,
        development=development,
        category=category,
        source=source,
    )
    if as_json:
        adapter: TypeAdapter[list[ListedEdit]] = TypeAdapter(list[ListedEdit])
        print(adapter.dump_json(rows, indent=2).decode())
        return

    print("edit_id\tsplit\tsource\tcategory\tupstream\ttoolchain\twitness")
    for row in rows:
        print(
            f"{row.edit_id}\t{row.split}\t{row.source}\t{row.category}\t"
            f"{row.upstream}\t{row.toolchain}\t{row.witness_kind}"
        )


@app.command("info")
def cmd_info(
    edit_id: Annotated[str, typer.Argument(help="Edit identifier (e.g. ramsey/clique-size-four).")],
    diff: Annotated[
        bool,
        typer.Option("--diff", help="Include unified diff against the pinned upstream snapshot."),
    ] = False,
    as_json: Annotated[
        bool,
        typer.Option("--json", help="Emit structured JSON."),
    ] = False,
    data_dir: DataDirOption = None,
) -> None:
    """Show target definition, planted mutation, pre-audit category, and optional diff."""
    root = resolve_data_dir(data_dir)
    try:
        detail = get_edit_detail(root, edit_id, include_diff=diff)
    except KeyError as exc:
        typer.echo(str(exc), err=True)
        raise typer.Exit(code=1) from exc

    if as_json:
        print(detail.model_dump_json(indent=2))
        return

    print(f"Edit:        {detail.item.edit_id} ({detail.item.split}, {detail.item.source})")
    print(f"Category:    {detail.item.category}")
    print(f"Upstream:    {detail.upstream.name} @ {detail.upstream.commit[:12]} ({detail.upstream.toolchain})")
    print(f"Target file: {detail.item.target_file}")
    print(f"Declaration: {detail.development.solution_declaration}")
    print(f"Witness:     {detail.item.witness_kind} ({detail.item.witness_file or '-'})")
    if detail.item.sed:
        print(f"Sed edit:    {detail.item.sed}")
    if detail.item.reason:
        print(f"Rationale:   {detail.item.reason}")
    if detail.diff is not None:
        print("\n--- Unified Diff ---")
        print(detail.diff.rstrip("\n"))


@app.command("review")
def cmd_review(
    edit_id: Annotated[
        str | None,
        typer.Argument(help="Optional single edit id (omit to generate a scoped review packet)."),
    ] = None,
    blind: Annotated[
        bool,
        typer.Option("--blind/--no-blind", help="Emit verdict-free blind review cards (hides labels & reasons)."),
    ] = True,
    scope: Annotated[
        ReviewScope,
        typer.Option("--scope", "-s", help="Scope when generating a multi-item review packet."),
    ] = "track2-packet",
    fmt: Annotated[
        ReviewFormat,
        typer.Option("--format", "-f", help="Output format: markdown, json, html, or packet (dir with HTML+MD+JSON)."),
    ] = "markdown",
    out: Annotated[
        Path | None,
        typer.Option("--out", "-o", help="Output file path (or directory when --format packet)."),
    ] = None,
    suite: Annotated[
        str,
        typer.Option("--suite", help="Reference suite id for (P3) fidelity cards."),
    ] = "v1-claude-blind-56",
    seed: Annotated[
        int | None,
        typer.Option("--seed", help="Optional deterministic seed (omitted in blind mode to use a fresh random seed)."),
    ] = None,
    emit_key: Annotated[
        Path | None,
        typer.Option("--emit-key", help="Optional separate path to write private card_id -> edit_id answer key."),
    ] = None,
    data_dir: DataDirOption = None,
) -> None:
    """Emit verdict-free blind review cards (Markdown, JSON, or interactive paper-theme HTML)."""
    root = resolve_data_dir(data_dir)
    if fmt == "packet":
        if out is None:
            typer.echo("--out <directory> is required when --format packet", err=True)
            raise typer.Exit(code=2)
        packet, written = write_review_packet(
            root,
            out,
            scope=scope,
            blind=blind,
            suite_id=suite,
            seed=seed,
            emit_key=emit_key,
        )
        print(
            f"Wrote {packet.card_count} edit cards + {packet.reference_card_count} reference suites "
            f"({packet.packet_id}):"
        )
        for p in written:
            print(f"  - {p}")
        return

    packet, answer_key = build_review_packet(
        root,
        edit_id=edit_id,
        scope=scope,
        blind=blind,
        suite_id=suite,
        seed=seed,
    )
    if emit_key is not None:
        import json

        key_path = emit_key.expanduser().resolve()
        key_path.parent.mkdir(parents=True, exist_ok=True)
        key_path.write_text(json.dumps(answer_key, indent=2) + "\n", encoding="utf-8")

    if fmt == "json":
        rendered = packet.model_dump_json(indent=2) + "\n"
    elif fmt == "html":
        rendered = render_interactive_html(packet)
    else:
        rendered = render_packet_markdown(packet)

    if out is not None:
        out_path = out.expanduser().resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")
        print(f"Wrote {out_path} ({packet.card_count} edit cards, {packet.reference_card_count} ref suites)")
    else:
        print(rendered, end="")


@app.command("warmup")
def cmd_warmup(
    upstream: Annotated[
        str | None,
        typer.Option("--upstream", "-u", help="Warm only one upstream (default: all 4 upstreams)."),
    ] = None,
    fetch_cache: Annotated[
        bool,
        typer.Option("--fetch-cache/--no-fetch-cache", help="Also warm shared Mathlib .lake caches."),
    ] = True,
    data_dir: DataDirOption = None,
) -> None:
    """Fetch pinned upstream repositories and prepare shared per-upstream .lake caches."""
    warmed = warmup_upstreams(
        resolve_data_dir(data_dir),
        upstream_filter=upstream,
        fetch_mathlib_cache=fetch_cache,
    )
    for name in warmed:
        print(f"Warmed upstream: {name}")


@app.command("checkout")
def cmd_checkout(
    edit_id: Annotated[str, typer.Argument(help="Edit identifier (e.g. ramsey/clique-size-four).")],
    workspace: Annotated[
        Path,
        typer.Option("--workspace", "-w", help="Destination directory for the isolated workspace."),
    ],
    at: Annotated[
        VersionSide,
        typer.Option("--at", help="Check out the edited (planted) or original (unedited) definition."),
    ] = "edited",
    build: Annotated[
        bool,
        typer.Option("--build/--no-build", help="Compile the target Lean module after checkout."),
    ] = True,
    sandbox: Annotated[
        SandboxMode,
        typer.Option("--sandbox", help="Build sandbox mode (auto, bwrap, none)."),
    ] = "auto",
    data_dir: DataDirOption = None,
) -> None:
    """Materialize an isolated, history-free Lean 4 workspace for one Errata item."""
    receipt = checkout_edit(
        resolve_data_dir(data_dir),
        edit_id,
        workspace,
        side=at,
        build=build,
        sandbox_mode=sandbox,
    )
    print(receipt.model_dump_json(indent=2))


def main() -> None:
    """Console script entry point."""
    app()


if __name__ == "__main__":
    main()
