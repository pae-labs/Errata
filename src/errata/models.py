"""Typed Pydantic models for the Errata Lean 4 benchmark."""
from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

SplitName = Literal["calibration", "evaluation"]
EditSource = Literal["identity", "hand", "generated"]
EditCategory = Literal[
    "identity",
    "instance-falsifying",
    "theorem-equivalent",
    "non-equivalent-range-preserving",
    "unjudged-calibration",
]
WitnessKind = Literal["lean-closed", "analytical", "none"]
VersionSide = Literal["original", "edited"]
SandboxMode = Literal["auto", "bwrap", "none"]
ReviewScope = Literal["all", "evaluation", "calibration", "track2-packet"]
ReviewFormat = Literal["markdown", "json", "html", "packet"]


class _FrozenModel(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class UpstreamSpec(_FrozenModel):
    """Pinned upstream repository and Lean toolchain specification."""

    name: str = Field(min_length=1)
    repository: str = Field(min_length=1)
    commit: str = Field(min_length=1)
    workspace: str = Field(min_length=1)
    lean_dir: str = Field(min_length=1)
    toolchain: str = Field(min_length=1)


class DevelopmentRecord(_FrozenModel):
    """Metadata for one proved Lean 4 research development in Errata."""

    name: str = Field(min_length=1)
    split: SplitName
    upstream: str = Field(min_length=1)
    toolchain: str = Field(min_length=1)
    manifest_file: str = Field(min_length=1)
    target_file: str = Field(min_length=1)
    snapshot_file: str = Field(min_length=1)
    snapshot_sha256: str = Field(min_length=64, max_length=64)
    solution_module: str = Field(min_length=1)
    solution_declaration: str = Field(min_length=1)
    lean_options: list[str] = Field(default_factory=list)
    claim_source: str = Field(min_length=1)
    claim_reading: str = Field(min_length=1)
    hand_edit_count: int = Field(ge=0)
    generated_edit_count: int = Field(ge=0)


class EditItem(_FrozenModel):
    """One benchmark item (planted edit or unedited identity control)."""

    edit_id: str = Field(min_length=1)
    development: str = Field(min_length=1)
    short_id: str = Field(min_length=1)
    split: SplitName
    source: EditSource
    category: EditCategory
    sed: str | None = None
    target_file: str = Field(min_length=1)
    reason: str = ""
    witness_file: str | None = None
    witness_kind: WitnessKind = "none"


class EvaluationCategoryCounts(_FrozenModel):
    """Pre-audit category totals for the 69 evaluation planted edits."""

    instance_falsifying: int = Field(alias="instance-falsifying", ge=0)
    theorem_equivalent: int = Field(alias="theorem-equivalent", ge=0)
    non_equivalent_range_preserving: int = Field(alias="non-equivalent-range-preserving", ge=0)

    model_config = ConfigDict(extra="forbid", frozen=True, populate_by_name=True)


class SelectionSummary(_FrozenModel):
    """Frozen counts summarizing the Errata benchmark."""

    developments_total: int = Field(ge=0)
    developments_calibration: int = Field(ge=0)
    developments_evaluation: int = Field(ge=0)
    planted_edits_total: int = Field(ge=0)
    planted_edits_calibration: int = Field(ge=0)
    planted_edits_evaluation: int = Field(ge=0)
    controls_total: int = Field(ge=0)
    evaluation_categories: EvaluationCategoryCounts
    evaluation_lean_witnessed_instance_falsifying: int = Field(ge=0)
    evaluation_analytical_instance_falsifying: int = Field(ge=0)


class SelectionManifest(_FrozenModel):
    """Top-level frozen selection.json manifest."""

    schema_version: str = Field(min_length=1)
    benchmark: Literal["Errata"]
    summary: SelectionSummary
    developments: list[DevelopmentRecord]
    items: list[EditItem]


class ReferenceEntry(_FrozenModel):
    """One development's blind reference Lean file inside a versioned suite."""

    development: str = Field(min_length=1)
    split: SplitName
    file: str = Field(min_length=1)
    claim_count: int = Field(ge=0)
    claims: list[str]
    sha256: str = Field(min_length=64, max_length=64)


class ReferenceSuiteManifest(_FrozenModel):
    """Manifest for a versioned blind reference suite (e.g. v1-claude-blind-56)."""

    suite_id: str = Field(min_length=1)
    description: str = Field(min_length=1)
    evaluation_claim_count: int = Field(ge=0)
    calibration_claim_count: int = Field(ge=0)
    entries: list[ReferenceEntry]


class ListedEdit(_FrozenModel):
    """Compact row emitted by `errata list`."""

    edit_id: str
    development: str
    split: SplitName
    source: EditSource
    category: EditCategory
    upstream: str
    toolchain: str
    witness_kind: WitnessKind
    target_file: str


class EditDetail(_FrozenModel):
    """Detailed view emitted by `errata info`."""

    item: EditItem
    development: DevelopmentRecord
    upstream: UpstreamSpec
    diff: str | None = None


class VerifyReport(_FrozenModel):
    """Structured result emitted by `errata verify`."""

    ok: bool
    data_dir: str
    selection_sha256: str
    checksum_files_checked: int
    developments_checked: int
    items_checked: int
    sed_edits_verified: int
    witnesses_checked: int
    reference_suites_checked: int
    errors: list[str]


class CheckoutReceipt(_FrozenModel):
    """Receipt written to `.errata.json` inside a checked-out workspace."""

    edit_id: str
    development: str
    split: SplitName
    side: VersionSide
    upstream: str
    commit: str
    toolchain: str
    target_file: str
    workspace: str
    lean_root: str
    built: bool
    sandbox: str
    elapsed_seconds: float


class BlindReviewCard(_FrozenModel):
    """Verdict-free review card for blind human or multi-agent auditing."""

    card_id: str
    development: str
    split: SplitName
    stratum: str
    target_file: str
    solution_module: str
    solution_declaration: str
    toolchain: str
    claim_source: str
    claim_reading: str
    original_source: str
    edited_source: str
    unified_diff: str
    is_unedited_control_hidden: bool = Field(
        default=False,
        exclude=True,
    )


class ReferenceFidelityCard(_FrozenModel):
    """Blind (P3) reference fidelity card pairing manuscript prose with Lean oracle claims."""

    development: str
    split: SplitName
    suite_id: str
    claim_source: str
    claim_reading: str
    target_file: str
    original_source: str
    reference_file: str
    reference_source: str
    claims: list[str]


class BlindReviewPacket(_FrozenModel):
    """Complete verdict-free blind audit packet (edit taxonomy + P3 reference fidelity)."""

    packet_id: str
    benchmark: Literal["Errata"]
    scope: ReviewScope
    blind: bool
    suite_id: str
    card_count: int
    reference_card_count: int
    cards: list[BlindReviewCard]
    reference_cards: list[ReferenceFidelityCard]
