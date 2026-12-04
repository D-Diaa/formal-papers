module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.SequentialWeb

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Quasi-(LB) Spaces and Ordered Strict Webs

This module develops Valdivia's theory of quasi-(LB) locally convex spaces (`[QLB]`), fast
convergence, fast closed subspaces, fast (pre)compact subsets, and ordered strict webs:

1. **Fast convergence, fast closedness, and fast (pre)compactness** (`[QLB, p. 150]`,
   `[PCB, 5.1.29, 6.1.20]`):
   `PaperLib.FastTendsto`, `PaperLib.IsFastClosed`, `PaperLib.IsAmbientFastClosed`,
   `PaperLib.IsFastPrecompact`, `PaperLib.IsFastCompact`, together with topological and Mackey
   implications and closed-subspace stability.
2. **Quasi-(LB) representations and Valdivia's web equivalence (`[QLB, 4.1]`)**:
   `PaperLib.QuasiLBWeb`, `PaperLib.IsQuasiLB`, `PaperLib.QuasiLBWeb.strandSet`, the canonical
   ordered strict De Wilde réseaux web `PaperLib.QuasiLBWeb.toReseauWeb`, the canonical ordered
   tight Robertson web `PaperLib.QuasiLBWeb.toRobertsonWeb`, the converse
   `PaperLib.ReseauWeb.toQuasiLBWeb`, the full characterizations
   `PaperLib.isQuasiLB_iff_exists_strict_reseauWeb` and
   `PaperLib.isQuasiLB_iff_exists_tight_robertsonWeb`, and Cascales's sequence absorption lemma
   `PaperLib.QuasiLBWeb.exists_banachDisk_mem_of_seq` (`[Casc, 5.21]`).

## Main declarations

- `PaperLib.FastTendsto`, `PaperLib.fastTendsto_iff`, `PaperLib.FastTendsto.tendsto`,
  `PaperLib.FastTendsto.mackeyTendsto`: fast convergence in the Banach span of a Banach disk.
- `PaperLib.IsFastClosed`, `PaperLib.isFastClosed_iff`, `PaperLib.IsFastClosed.isClosed_diskSpan`,
  `PaperLib.IsAmbientFastClosed`, `PaperLib.isAmbientFastClosed_iff`,
  `PaperLib.IsClosed.isAmbientFastClosed`, `PaperLib.IsAmbientFastClosed.isFastClosed`,
  `PaperLib.IsClosed.isFastClosed`, `PaperLib.IsClosed.completeSpace_inter_diskSpan`,
  `PaperLib.IsFastPrecompact`, `PaperLib.isFastPrecompact_iff`, `PaperLib.IsFastCompact`,
  `PaperLib.isFastCompact_iff`, `PaperLib.IsFastCompact.isFastPrecompact`,
  `PaperLib.IsFastCompact.isCompact`, `PaperLib.IsFastPrecompact.totallyBounded`: fast closed
  subspaces and fast (pre)compact subsets.
- `PaperLib.QuasiLBWeb`, `PaperLib.IsQuasiLB`, `PaperLib.isQuasiLB_iff`,
  `PaperLib.QuasiLBWeb.strandSet`, `PaperLib.QuasiLBWeb.toReseauWeb`,
  `PaperLib.QuasiLBWeb.toRobertsonWeb`, `PaperLib.ReseauWeb.toQuasiLBWeb`,
  `PaperLib.isQuasiLB_iff_exists_strict_reseauWeb`,
  `PaperLib.isQuasiLB_iff_exists_tight_robertsonWeb`,
  `PaperLib.QuasiLBWeb.exists_banachDisk_mem_of_seq`: quasi-(LB) spaces and Valdivia's ordered
  strict web equivalence.

## References

- `[QLB]` M. Valdivia, *Quasi-LB-Spaces*, J. London Math. Soc. (2) 35 (1987), no. 1, 149–168,
  DOI `10.1112/jlms/s2-35.1.149`.
- `[PCB]` P. Pérez Carreras and J. Bonet, *Barrelled Locally Convex Spaces*, North-Holland
  Mathematics Studies 131, North-Holland, Amsterdam, 1987.
- `[Casc]` B. Cascales, sequence absorption lemma for quasi-(LB) representations (`5.21(i), p. 43`);
  see also J. Kąkol, W. Kubiś, and M. López-Pellicer, *Descriptive Topology in Selected Topics of
  Functional Analysis*, Developments in Mathematics 24, Springer, 2011.
- `[WR]` W. Robertson, *On the closed graph theorem and spaces with webs*, Proc. London Math.
  Soc. (3) 24 (1972), 692–738.
-/

public section

open Bornology Filter Function Set Topology
open scoped BigOperators Pointwise

namespace PaperLib

section FastConcepts
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A family `u : α → E` **fast converges** to `y ∈ E` along `l` (`FastTendsto u l y`) if there
exists a Banach disk `B ⊆ E` and `v : α → DiskSpan B` converging to `0` in `(DiskSpan B, ‖·‖_B)`
with `u a - y = (v a : E)` eventually along `l` (`[PCB, 6.1.20]`). -/
@[expose] def FastTendsto {α : Type*} (u : α → E) (l : Filter α) (y : E) : Prop :=
  ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ v : α → DiskSpan B,
    Tendsto v l (𝓝 0) ∧ ∀ᶠ a in l, u a - y = (v a : E)

/-- Characterization of `FastTendsto`. -/
theorem fastTendsto_iff {α : Type*} {u : α → E} {l : Filter α} {y : E} :
    FastTendsto u l y ↔ ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ v : α → DiskSpan B,
      Tendsto v l (𝓝 0) ∧ ∀ᶠ a in l, u a - y = (v a : E) := Iff.rfl

/-- Fast convergence implies topological convergence. -/
theorem FastTendsto.tendsto [IsTopologicalAddGroup E] {α : Type*} {u : α → E} {l : Filter α}
    {y : E} (h : FastTendsto u l y) : Tendsto u l (𝓝 y) := by
  rcases h with ⟨B, hB, v, hv, hev⟩
  have hcoe : Tendsto (fun a ↦ (v a : E)) l (𝓝 0) :=
    ((diskSpanInclusion B).continuous.tendsto 0).comp hv
  have hsub : Tendsto (fun a ↦ u a - y) l (𝓝 0) := hcoe.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using hsub.add (tendsto_const_nhds (x := y))

/-- Fast convergence implies Mackey convergence in any `T1Space` real TVS. -/
theorem FastTendsto.mackeyTendsto [T1Space E] {α : Type*} {u : α → E} {l : Filter α} {y : E}
    (h : FastTendsto u l y) : MackeyTendsto u l y := by
  rcases h with ⟨B, hB, v, hv, hev⟩
  refine ⟨B, hB.isBoundedDisk, fun a ↦ 2 * ‖v a‖, ?_, ?_⟩
  · simpa using hv.norm.const_mul 2
  · filter_upwards [hev] with a ha
    rw [ha]
    rcases eq_or_ne (v a) 0 with h0 | hne
    · refine ⟨0, hB.zero_mem, ?_⟩
      simp [h0]
    · exact DiskSpan.norm_lt_imp_mem_smul
        (by have hpos : 0 < ‖v a‖ := norm_pos_iff.mpr hne; linarith)

/-- A linear subspace `H ≤ E` is **fast closed** (`IsFastClosed H`, `[QLB, p. 150]`) if
`H ∩ DiskSpan B` is closed in `(DiskSpan B, ‖·‖_B)` for every Banach disk `B ⊆ E`. -/
@[expose] def IsFastClosed (H : Submodule ℝ E) : Prop :=
  ∀ B : Set E, ∀ [IsBanachDisk B], IsClosed {x : DiskSpan B | (x : E) ∈ H}

/-- Characterization of `IsFastClosed`. -/
theorem isFastClosed_iff {H : Submodule ℝ E} :
    IsFastClosed H ↔ ∀ B : Set E, ∀ [IsBanachDisk B], IsClosed {x : DiskSpan B | (x : E) ∈ H} :=
  Iff.rfl

/-- Every fast closed subspace satisfies `IsClosed {x : DiskSpan B | (x : E) ∈ H}` for each
Banach disk `B`. -/
theorem IsFastClosed.isClosed_diskSpan {H : Submodule ℝ E} (hH : IsFastClosed H) {B : Set E}
    [hB : IsBanachDisk B] : IsClosed {x : DiskSpan B | (x : E) ∈ H} :=
  hH B

/-- Ambient fast closedness: `H ∩ Submodule.span ℝ B` is closed in `Submodule.span ℝ B`
(equipped with the subspace topology inherited from `E`) for every Banach disk `B ⊆ E`. -/
@[expose] def IsAmbientFastClosed (H : Submodule ℝ E) : Prop :=
  ∀ B : Set E, ∀ [IsBanachDisk B], IsClosed {x : Submodule.span ℝ B | (x : E) ∈ H}

/-- Characterization of `IsAmbientFastClosed`. -/
theorem isAmbientFastClosed_iff {H : Submodule ℝ E} :
    IsAmbientFastClosed H ↔
      ∀ B : Set E, ∀ [IsBanachDisk B], IsClosed {x : Submodule.span ℝ B | (x : E) ∈ H} :=
  Iff.rfl

/-- Every closed linear subspace is ambient fast closed. -/
theorem IsClosed.isAmbientFastClosed {H : Submodule ℝ E} (hH : IsClosed (H : Set E)) :
    IsAmbientFastClosed H := fun _ _ ↦
  hH.preimage continuous_subtype_val

/-- Every ambient fast closed subspace is fast closed in the sense of `[QLB, p. 150]`. -/
theorem IsAmbientFastClosed.isFastClosed [IsTopologicalAddGroup E] {H : Submodule ℝ E}
    (hH : IsAmbientFastClosed H) : IsFastClosed H := fun B _ ↦
  (hH B).preimage ((diskSpanInclusion B).continuous.subtype_mk fun x ↦ DiskSpan.coe_mem B x)

/-- Every closed linear subspace is fast closed. -/
theorem IsClosed.isFastClosed [IsTopologicalAddGroup E] {H : Submodule ℝ E}
    (hH : IsClosed (H : Set E)) : IsFastClosed H := fun B _ ↦
  hH.preimage (diskSpanInclusion B).continuous

/-- For every closed linear subspace `H` of a real topological vector space `E` with
`[IsTopologicalAddGroup E]` and every Banach disk `B ⊆ E`, `{x : DiskSpan B // (x : E) ∈ H}`
is complete. -/
theorem IsClosed.completeSpace_inter_diskSpan [IsTopologicalAddGroup E] {H : Submodule ℝ E}
    (hH : IsClosed (H : Set E)) {B : Set E} [hB : IsBanachDisk B] :
    CompleteSpace {x : DiskSpan B // (x : E) ∈ H} := by
  have hcl : IsClosed {x : DiskSpan B | (x : E) ∈ H} :=
    hH.preimage (diskSpanInclusion B).continuous
  exact hcl.completeSpace_coe

/-- A subset `A ⊆ E` is **fast precompact** (`IsFastPrecompact A`) if there exists a Banach disk
`B ⊆ E` and a totally bounded subset `K ⊆ DiskSpan B` whose coercion image in `E` is `A`
(`[PCB, 6.1.20]`). -/
@[expose] def IsFastPrecompact (A : Set E) : Prop :=
  ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ K : Set (DiskSpan B),
    TotallyBounded K ∧ (fun x : DiskSpan B ↦ (x : E)) '' K = A

/-- Characterization of `IsFastPrecompact`. -/
theorem isFastPrecompact_iff {A : Set E} :
    IsFastPrecompact A ↔ ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ K : Set (DiskSpan B),
      TotallyBounded K ∧ (fun x : DiskSpan B ↦ (x : E)) '' K = A := Iff.rfl

/-- A subset `A ⊆ E` is **fast compact** (`IsFastCompact A`) if there exists a Banach disk
`B ⊆ E` and a compact subset `K ⊆ DiskSpan B` whose coercion image in `E` is `A`
(`[PCB, 6.1.20]`). -/
@[expose] def IsFastCompact (A : Set E) : Prop :=
  ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ K : Set (DiskSpan B),
    IsCompact K ∧ (fun x : DiskSpan B ↦ (x : E)) '' K = A

/-- Characterization of `IsFastCompact`. -/
theorem isFastCompact_iff {A : Set E} :
    IsFastCompact A ↔ ∃ B : Set E, ∃ _ : IsBanachDisk B, ∃ K : Set (DiskSpan B),
      IsCompact K ∧ (fun x : DiskSpan B ↦ (x : E)) '' K = A := Iff.rfl

/-- Every fast compact set is fast precompact. -/
theorem IsFastCompact.isFastPrecompact {A : Set E} (hA : IsFastCompact A) :
    IsFastPrecompact A :=
  let ⟨B, hB, K, hK, hKA⟩ := hA
  ⟨B, hB, K, hK.totallyBounded, hKA⟩

/-- Every fast compact subset of a real topological vector space with `[IsTopologicalAddGroup E]`
is compact. -/
theorem IsFastCompact.isCompact [IsTopologicalAddGroup E] {A : Set E} (hA : IsFastCompact A) :
    IsCompact A := by
  rcases hA with ⟨B, hB, K, hK, rfl⟩
  exact hK.image (diskSpanInclusion B).continuous

end FastConcepts

section FastUniform
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

/-- Every fast precompact subset of a uniform TVS is totally bounded. -/
theorem IsFastPrecompact.totallyBounded [IsUniformAddGroup E] {A : Set E}
    (hA : IsFastPrecompact A) : TotallyBounded A := by
  rcases hA with ⟨B, hB, K, hK, rfl⟩
  exact hK.image (diskSpanInclusion B).uniformContinuous

end FastUniform

section QuasiLBDefinitions

/-- A **quasi-(LB) representation** (`QuasiLBWeb F`, `[QLB, p. 151]`) on a real TVS `F` is a
monotone family of Banach disks `{A_α : α ∈ ℕ → ℕ}` covering `F`. -/
structure QuasiLBWeb (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] where
  /-- Banach disk indexed by `α : ℕ → ℕ`. -/
  sets : (ℕ → ℕ) → Set F
  /-- Each `sets α` is a Banach disk in `F`. -/
  banachDisk : ∀ α : ℕ → ℕ, IsBanachDisk (sets α)
  /-- Covering property `⋃ α, sets α = univ`. -/
  iUnion_eq_univ : (⋃ α : ℕ → ℕ, sets α) = univ
  /-- Componentwise monotonicity `α ≤ β → sets α ⊆ sets β`. -/
  mono : ∀ ⦃α β : ℕ → ℕ⦄, α ≤ β → sets α ⊆ sets β

/-- A real TVS `F` is a **quasi-(LB) space** (`IsQuasiLB F`, `[QLB, p. 151]`) if it admits a
quasi-(LB) representation. -/
class IsQuasiLB (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] : Prop where
  /-- Existence of a quasi-(LB) representation on `F`. -/
  nonempty_quasiLBWeb : Nonempty (QuasiLBWeb F)

/-- Characterization of `IsQuasiLB`. -/
theorem isQuasiLB_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] : IsQuasiLB F ↔ Nonempty (QuasiLBWeb F) :=
  ⟨fun h ↦ h.nonempty_quasiLBWeb, fun h ↦ ⟨h⟩⟩

namespace QuasiLBWeb
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The strand union `U_{m₁⋯m_k} = ⋃ { A_α : ∀ i : Fin (k + 1), α i = t i }` associated to a
quasi-(LB) representation (`[QLB, 4.1]`). -/
@[expose] def strandSet (Q : QuasiLBWeb F) (k : ℕ) (t : Fin (k + 1) → ℕ) : Set F :=
  ⋃ (α : ℕ → ℕ) (_ : ∀ i : Fin (k + 1), α i = t i), Q.sets α

/-- Membership characterization for `Q.strandSet`. -/
theorem mem_strandSet_iff (Q : QuasiLBWeb F) (k : ℕ) (t : Fin (k + 1) → ℕ)
    {x : F} : x ∈ Q.strandSet k t ↔ ∃ α : ℕ → ℕ, (∀ i : Fin (k + 1), α i = t i) ∧ x ∈ Q.sets α :=
  by simp [strandSet]

/-- Stepwise decreasing inclusion along strands of a quasi-(LB) representation. -/
theorem strandSet_snoc_subset (Q : QuasiLBWeb F) (k : ℕ) (t : Fin (k + 1) → ℕ) (n : ℕ) :
    Q.strandSet (k + 1) (Fin.snoc t n) ⊆ Q.strandSet k t := by
  intro x hx
  rcases (Q.mem_strandSet_iff (k + 1) (Fin.snoc t n)).mp hx with ⟨α, hα, hxα⟩
  exact (Q.mem_strandSet_iff k t).mpr ⟨α, fun i ↦ by simpa using hα i.castSucc, hxα⟩

/-- Every `Q.strandSet k t` is absolutely convex over `ℝ`. -/
theorem absConvex_strandSet (Q : QuasiLBWeb F) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    AbsConvex ℝ (Q.strandSet k t) := by
  refine ⟨balanced_iff_smul_mem.mpr fun c hc x hx ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · rcases (Q.mem_strandSet_iff k t).mp hx with ⟨α, hα, hxα⟩
    exact (Q.mem_strandSet_iff k t).mpr
      ⟨α, hα, (Q.banachDisk α).balanced.smul_mem hc hxα⟩
  · rcases (Q.mem_strandSet_iff k t).mp hx with ⟨α, hα, hxα⟩
    rcases (Q.mem_strandSet_iff k t).mp hy with ⟨β, hβ, hyβ⟩
    let γ : ℕ → ℕ := fun n ↦ max (α n) (β n)
    have hγ_eq : ∀ i : Fin (k + 1), γ i = t i := fun i ↦ by
      simp [γ, hα i, hβ i]
    have hxγ : x ∈ Q.sets γ := Q.mono (fun n ↦ le_max_left _ _) hxα
    have hyγ : y ∈ Q.sets γ := Q.mono (fun n ↦ le_max_right _ _) hyβ
    exact (Q.mem_strandSet_iff k t).mpr
      ⟨γ, hγ_eq, (Q.banachDisk γ).convex hxγ hyγ ha hb hab⟩

/-- Canonical De Wilde réseaux web associated to a quasi-(LB) representation (`[QLB, 4.1]`). -/
@[expose] def toReseauWeb (Q : QuasiLBWeb F) : ReseauWeb F where
  sets := Q.strandSet
  absConvex := Q.absConvex_strandSet
  iUnion_zero := by
    ext x
    simp only [mem_iUnion, mem_strandSet_iff, mem_univ, iff_true]
    obtain ⟨α, hα⟩ := mem_iUnion.mp (Q.iUnion_eq_univ.symm ▸ mem_univ x)
    exact ⟨α 0, α, fun i ↦ by fin_cases i; rfl, hα⟩
  iUnion_succ k t := by
    ext x
    simp only [mem_iUnion, mem_strandSet_iff]
    constructor
    · rintro ⟨n, α, hα, hxα⟩
      exact ⟨α, fun i ↦ by simpa using hα i.castSucc, hxα⟩
    · rintro ⟨α, hα, hxα⟩
      refine ⟨α (k + 1), α, Fin.lastCases (Fin.snoc_last (α := fun _ ↦ ℕ) (α (k + 1)) t).symm
        fun j ↦ ?_, hxα⟩
      simpa using hα j

/-- Evaluation of `(Q.toReseauWeb).sets`. -/
@[simp, grind =] theorem toReseauWeb_sets (Q : QuasiLBWeb F) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    Q.toReseauWeb.sets k t = Q.strandSet k t := rfl

/-- `Q.toReseauWeb` is an ordered De Wilde réseaux web (`[QLB, 4.1]`). -/
theorem toReseauWeb_isOrdered (Q : QuasiLBWeb F) : Q.toReseauWeb.IsOrdered := by
  classical
  intro k r s hrs x hx
  rcases (Q.mem_strandSet_iff k r).mp hx with ⟨α, hα, hxα⟩
  let β : ℕ → ℕ := fun n ↦ if h : n < k + 1 then s ⟨n, h⟩ else α n
  have hle : α ≤ β := fun n ↦ by
    by_cases hn : n < k + 1
    · simp only [β, hn, ↓reduceDIte]
      have h1 : α n = r ⟨n, hn⟩ := hα ⟨n, hn⟩
      rw [h1]
      exact hrs ⟨n, hn⟩
    · simp only [β, hn, ↓reduceDIte, le_rfl]
  refine (Q.mem_strandSet_iff k s).mpr ⟨β, fun i ↦ ?_, Q.mono hle hxα⟩
  simp only [β, i.isLt, ↓reduceDIte]

private lemma series_of_strand_mem (Q : QuasiLBWeb F) (s : ℕ → ℕ) (x : ℕ → F)
    (hx : ∀ k, x k ∈ Q.strandSet k (fun i ↦ s i)) (p : ℕ) :
    ∃ γ : ℕ → ℕ, (∀ i : Fin (p + 1), γ i = s i) ∧ ∀ k ≥ p, x k ∈ Q.sets γ := by
  classical
  choose α hα hxα using fun k ↦ (Q.mem_strandSet_iff k (fun i ↦ s i)).mp (hx k)
  let γ : ℕ → ℕ := fun n ↦
    if n < p + 1 then s n else max (s n) ((Finset.range (n + 1)).sup (fun k ↦ α k n))
  refine ⟨γ, fun i ↦ ?_, fun k hk ↦ Q.mono (fun n ↦ ?_) (hxα k)⟩
  · simp only [γ, i.isLt, ↓reduceIte]
  · by_cases hn : n < p + 1
    · have hnk : n < k + 1 := Nat.lt_of_lt_of_le hn (Nat.add_le_add_right hk 1)
      simp only [γ, hn, ↓reduceIte]
      exact le_of_eq (hα k ⟨n, hnk⟩)
    · simp only [γ, hn, ↓reduceIte]
      rcases le_or_gt k n with hkn | hnk
      · exact le_trans (Finset.le_sup (f := fun j ↦ α j n)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))) (le_max_right _ _)
      · exact le_trans (le_of_eq (hα k ⟨n, Nat.lt_succ_of_lt hnk⟩)) (le_max_left _ _)

/-- `Q.toReseauWeb` is a strict De Wilde réseaux web in any Hausdorff TVS (`[QLB, 4.1]`). -/
theorem toReseauWeb_isStrict [IsTopologicalAddGroup F] [T2Space F] (Q : QuasiLBWeb F) :
    Q.toReseauWeb.IsStrict := by
  intro s
  refine ⟨fun k ↦ (1 / 2 : ℝ) ^ (k + 2), fun _ ↦ by positivity, fun x μ hx hμ ↦ ?_⟩
  obtain ⟨γ₀, _, hxγ₀⟩ := Q.series_of_strand_mem s x hx 0
  have hB₀ : IsBanachDisk (Q.sets γ₀) := Q.banachDisk γ₀
  let y₀ : ℕ → DiskSpan (Q.sets γ₀) := fun k ↦
    μ k • DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hxγ₀ k (Nat.zero_le k)))
  have hy₀_coe : ∀ k, (y₀ k : F) = μ k • x k := fun k ↦ rfl
  have hy₀_norm : ∀ k, ‖y₀ k‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have hsmul : y₀ k =
        μ k • DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hxγ₀ k (Nat.zero_le k))) := rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    have hy1 : ‖DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hxγ₀ k (Nat.zero_le k)))‖ ≤
        1 := DiskSpan.norm_le_one_of_mem (by simpa using hxγ₀ k (Nat.zero_le k))
    calc |μ k| * ‖DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hxγ₀ k (Nat.zero_le k)))‖
        ≤ (1 / 2 : ℝ) ^ (k + 2) * 1 :=
          mul_le_mul (hμ k) hy1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 2) := mul_one _
  have hsum_all : Summable y₀ :=
    Summable.of_norm_bounded
      (summable_geometric_two.comp_injective (fun a b hab ↦ by omega)) hy₀_norm
  let full : F := ((∑' k : ℕ, y₀ k : DiskSpan (Q.sets γ₀)) : F)
  have hfull_sum : HasSum (fun k : ℕ ↦ μ k • x k) full := by
    have h1 := hsum_all.hasSum.map (diskSpanInclusion (Q.sets γ₀))
      (diskSpanInclusion (Q.sets γ₀)).continuous
    exact h1.congr_fun fun k ↦ hy₀_coe k
  let out : ℕ → F := fun p ↦ full - ∑ j ∈ Finset.range p, μ j • x j
  have hout_sum : ∀ p : ℕ, HasSum (fun r : ℕ ↦ μ (p + r) • x (p + r)) (out p) := fun p ↦ by
    have heq : full = out p + ∑ i ∈ Finset.range p, μ i • x i := (sub_add_cancel full _).symm
    exact ((hasSum_nat_add_iff p).mpr (heq ▸ hfull_sum)).congr_fun fun r ↦ by rw [add_comm p r]
  refine ⟨out, hout_sum, fun p ↦ ?_⟩
  obtain ⟨γ, hγ_eq, hxγ⟩ := Q.series_of_strand_mem s x hx p
  have hB : IsBanachDisk (Q.sets γ) := Q.banachDisk γ
  let y : ℕ → DiskSpan (Q.sets γ) := fun r ↦
    μ (p + r) • DiskSpan.ofMem (Q.sets γ)
      (Submodule.subset_span (hxγ (p + r) (Nat.le_add_right p r)))
  have hy_norm : ∀ r, ‖y r‖ ≤ (1 / 2 : ℝ) ^ (p + r + 2) := fun r ↦ by
    have hsmul : y r = μ (p + r) •
        DiskSpan.ofMem (Q.sets γ) (Submodule.subset_span (hxγ (p + r) (Nat.le_add_right p r))) :=
      rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    have hy1 : ‖DiskSpan.ofMem (Q.sets γ)
        (Submodule.subset_span (hxγ (p + r) (Nat.le_add_right p r)))‖ ≤ 1 :=
      DiskSpan.norm_le_one_of_mem (by simpa using hxγ (p + r) (Nat.le_add_right p r))
    calc |μ (p + r)| * ‖DiskSpan.ofMem (Q.sets γ)
            (Submodule.subset_span (hxγ (p + r) (Nat.le_add_right p r)))‖
        ≤ (1 / 2 : ℝ) ^ (p + r + 2) * 1 :=
          mul_le_mul (hμ (p + r)) hy1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (p + r + 2) := mul_one _
  have htsum_bound : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (p + r + 2)) :=
    summable_geometric_two.comp_injective (fun a b hab ↦ by omega)
  have hsum_y : Summable y := Summable.of_norm_bounded htsum_bound hy_norm
  let w : DiskSpan (Q.sets γ) := ∑' r : ℕ, y r
  have hw_sum : HasSum (fun r ↦ μ (p + r) • x (p + r)) (w : F) := by
    have h1 := hsum_y.hasSum.map (diskSpanInclusion (Q.sets γ))
      (diskSpanInclusion (Q.sets γ)).continuous
    exact h1.congr_fun fun r ↦ rfl
  have hout_eq : out p = (w : F) := (hout_sum p).unique hw_sum
  have hw_norm : ‖w‖ < 1 := by
    have h1 : ‖w‖ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (p + r + 2) := by
      refine le_of_tendsto hsum_y.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N ↦ ?_)
      calc ‖∑ r ∈ Finset.range N, y r‖
          ≤ ∑ r ∈ Finset.range N, ‖y r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (p + r + 2) :=
            Finset.sum_le_sum fun r _ ↦ hy_norm r
        _ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (p + r + 2) :=
            htsum_bound.sum_le_tsum (Finset.range N) fun r _ ↦ by positivity
    have hgeom : (∑' r : ℕ, (1 / 2 : ℝ) ^ (p + r + 2)) = (1 / 2 : ℝ) ^ (p + 1) := by
      have hpow : (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (p + r + 2)) =
          fun r : ℕ ↦ (1 / 2 : ℝ) ^ (p + 2) * (1 / 2 : ℝ) ^ r := by
        ext r; ring
      rw [hpow, tsum_mul_left, tsum_geometric_two]; ring
    have hp1 : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by positivity) (by norm_num) (by omega)
    linarith
  obtain ⟨u, hu, hu_eq⟩ := DiskSpan.norm_lt_imp_mem_smul hw_norm
  have hu_eq' : u = (w : F) := by simpa using hu_eq
  exact (Q.mem_strandSet_iff p (fun i ↦ s i)).mpr ⟨γ, hγ_eq, hout_eq ▸ hu_eq' ▸ hu⟩

/-- Canonical ordered tight Robertson web `W.sets k t = (1 / 2 : ℝ) ^ k • Q.strandSet k t`
associated to a quasi-(LB) representation (`[QLB, 4.1]`). -/
@[expose] noncomputable def toRobertsonWeb (Q : QuasiLBWeb F) : RobertsonWeb F where
  sets k t := (1 / 2 : ℝ) ^ k • Q.strandSet k t
  absConvex k t :=
    ⟨(Q.absConvex_strandSet k t).1.smul ((1 / 2 : ℝ) ^ k),
      (Q.absConvex_strandSet k t).2.smul ((1 / 2 : ℝ) ^ k)⟩
  add_subset k t n := by
    refine (add_subset_add (smul_set_mono (Q.strandSet_snoc_subset k t n))
      (smul_set_mono (Q.strandSet_snoc_subset k t n))).trans ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
      (Q.absConvex_strandSet k t).2 hx hy (by positivity) (by positivity) (by norm_num), ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, pow_succ]
  absorbent_zero := by
    have h0 : (⋃ n₀ : ℕ, (1 / 2 : ℝ) ^ 0 • Q.strandSet 0 (fun _ ↦ n₀)) = univ := by
      simpa using Q.toReseauWeb.iUnion_zero
    rw [h0]
    exact absorbent_univ
  absorbsIn_succ k t x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    have hunion : (⋃ n : ℕ, (1 / 2 : ℝ) ^ (k + 1) • Q.strandSet (k + 1) (Fin.snoc t n)) =
        (1 / 2 : ℝ) ^ (k + 1) • Q.strandSet k t := by
      rw [← smul_set_iUnion]
      congr 1
      exact Q.toReseauWeb.iUnion_succ k t
    rw [hunion]
    refine ⟨2, by norm_num, fun c hc ↦ ?_⟩
    have hc0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
    have hc_le : ‖(2 * c⁻¹ : ℝ)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact mul_inv_le_one_of_le₀ hc (norm_nonneg c)
    refine ⟨(2 * c⁻¹ : ℝ) • ((1 / 2 : ℝ) ^ (k + 1) • y),
      ⟨(2 * c⁻¹ : ℝ) • y, (Q.absConvex_strandSet k t).1.smul_mem hc_le hy,
        by dsimp only; rw [smul_smul, smul_smul, mul_comm]⟩, ?_⟩
    dsimp only
    rw [smul_smul, smul_smul, pow_succ']
    congr 1
    field_simp

/-- `Q.toRobertsonWeb` is an ordered Robertson web (`[QLB, 4.1]`). -/
theorem toRobertsonWeb_isOrdered (Q : QuasiLBWeb F) : Q.toRobertsonWeb.IsOrdered :=
  fun k r s hrs ↦ smul_set_mono (Q.toReseauWeb_isOrdered k r s hrs)

/-- `Q.toRobertsonWeb` is a tight Robertson web in any Hausdorff TVS (`[QLB, 4.1]`). -/
theorem toRobertsonWeb_isTight [IsTopologicalAddGroup F] [T2Space F] (Q : QuasiLBWeb F) :
    Q.toRobertsonWeb.IsTight := by
  intro s x hx
  have hz_ex : ∀ k : ℕ, ∃ z ∈ Q.strandSet k (fun i ↦ s i), (1 / 2 : ℝ) ^ k • z = x k :=
    fun k ↦ hx k
  choose z hz_mem hz_eq using hz_ex
  obtain ⟨γ₀, _, hzγ₀⟩ := Q.series_of_strand_mem s z hz_mem 0
  have hB₀ : IsBanachDisk (Q.sets γ₀) := Q.banachDisk γ₀
  let y₀ : ℕ → DiskSpan (Q.sets γ₀) := fun k ↦
    (1 / 2 : ℝ) ^ k • DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hzγ₀ k (Nat.zero_le k)))
  have hy₀_coe : ∀ k, (y₀ k : F) = x k := fun k ↦ by
    dsimp [y₀]; exact hz_eq k
  have hy₀_norm : ∀ k, ‖y₀ k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hsmul : y₀ k = (1 / 2 : ℝ) ^ k •
        DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hzγ₀ k (Nat.zero_le k))) := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖DiskSpan.ofMem (Q.sets γ₀) (Submodule.subset_span (hzγ₀ k (Nat.zero_le k)))‖ ≤
        1 := DiskSpan.norm_le_one_of_mem (by simp [hzγ₀ k (Nat.zero_le k)])
    exact mul_le_of_le_one_right (by positivity) h1
  have hsum_all : Summable y₀ :=
    Summable.of_norm_bounded summable_geometric_two hy₀_norm
  let full : F := ((∑' k : ℕ, y₀ k : DiskSpan (Q.sets γ₀)) : F)
  have hfull_sum : HasSum x full := by
    have h1 : HasSum (fun k : ℕ ↦ (y₀ k : F)) full :=
      hsum_all.hasSum.map (diskSpanInclusion (Q.sets γ₀))
        (diskSpanInclusion (Q.sets γ₀)).continuous
    exact h1.congr_fun fun k ↦ (hy₀_coe k).symm
  let v : ℕ → F := fun m ↦ full - ∑ j ∈ Finset.range m, x j
  have hv_sum : ∀ m, HasSum (fun r ↦ x (m + r)) (v m) := fun m ↦ by
    have heq : full = v m + ∑ i ∈ Finset.range m, x i := (sub_add_cancel full _).symm
    exact ((hasSum_nat_add_iff m).mpr (heq ▸ hfull_sum)).congr_fun fun r ↦ by rw [add_comm m r]
  refine ⟨v, hv_sum, fun k ↦ ?_⟩
  obtain ⟨γ, hγ_eq, hzγ⟩ := Q.series_of_strand_mem s z hz_mem (k + 2)
  have hB : IsBanachDisk (Q.sets γ) := Q.banachDisk γ
  let y : ℕ → DiskSpan (Q.sets γ) := fun r ↦
    (1 / 2 : ℝ) ^ (k + 2 + r) •
      DiskSpan.ofMem (Q.sets γ) (Submodule.subset_span (hzγ (k + 2 + r) (Nat.le_add_right _ r)))
  have hy_coe : ∀ r, (y r : F) = x (k + 2 + r) := fun r ↦ by
    dsimp [y]; exact hz_eq (k + 2 + r)
  have hy_norm : ∀ r, ‖y r‖ ≤ (1 / 2 : ℝ) ^ (k + 2 + r) := fun r ↦ by
    have hsmul : y r = (1 / 2 : ℝ) ^ (k + 2 + r) • DiskSpan.ofMem (Q.sets γ)
        (Submodule.subset_span (hzγ (k + 2 + r) (Nat.le_add_right _ r))) := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖DiskSpan.ofMem (Q.sets γ)
        (Submodule.subset_span (hzγ (k + 2 + r) (Nat.le_add_right _ r)))‖ ≤ 1 :=
      DiskSpan.norm_le_one_of_mem (by simp [hzγ (k + 2 + r) (Nat.le_add_right _ r)])
    exact mul_le_of_le_one_right (by positivity) h1
  have htsum_bound : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2 + r)) :=
    summable_geometric_two.comp_injective (fun a b hab ↦ by omega)
  have hsum_y : Summable y := Summable.of_norm_bounded htsum_bound hy_norm
  let w : DiskSpan (Q.sets γ) := ∑' r : ℕ, y r
  have hw_sum : HasSum (fun r ↦ x (k + 2 + r)) (w : F) := by
    have h1 : HasSum (fun r : ℕ ↦ (y r : F)) (w : F) :=
      hsum_y.hasSum.map (diskSpanInclusion (Q.sets γ))
        (diskSpanInclusion (Q.sets γ)).continuous
    exact h1.congr_fun fun r ↦ (hy_coe r).symm
  have hv_eq : v (k + 2) = (w : F) := (hv_sum (k + 2)).unique hw_sum
  have hw_norm : ‖w‖ < (1 / 2 : ℝ) ^ k := by
    have h1 : ‖w‖ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (k + 2 + r) := by
      refine le_of_tendsto hsum_y.hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N ↦ ?_)
      calc ‖∑ r ∈ Finset.range N, y r‖
          ≤ ∑ r ∈ Finset.range N, ‖y r‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2 + r) :=
            Finset.sum_le_sum fun r _ ↦ hy_norm r
        _ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (k + 2 + r) :=
            htsum_bound.sum_le_tsum (Finset.range N) fun r _ ↦ by positivity
    have hgeom : (∑' r : ℕ, (1 / 2 : ℝ) ^ (k + 2 + r)) = (1 / 2 : ℝ) ^ (k + 1) := by
      have hpow : (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2 + r)) =
          fun r : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ r := by
        ext r; ring
      rw [hpow, tsum_mul_left, tsum_geometric_two]; ring
    have hlt : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)
    linarith
  obtain ⟨u, hu, hu_eq⟩ := DiskSpan.norm_lt_imp_mem_smul hw_norm
  have hγ_eq_k : ∀ i : Fin (k + 1), γ i = s i := fun i ↦ hγ_eq ⟨i.1, by omega⟩
  exact ⟨u, (Q.mem_strandSet_iff k (fun i ↦ s i)).mpr ⟨γ, hγ_eq_k, hu⟩, hv_eq ▸ hu_eq⟩

/-- Cascales's sequence absorption lemma (`[Casc, 5.21(i), p. 43]`):
if `(w_n)` in `F` and `r : ℕ → ℕ` satisfy `∀ l, ∃ N, ∀ n ≥ N, w n ∈ Q.strandSet l (fun i ↦ r i)`,
then there exists `β : ℕ → ℕ` such that `∀ n, w n ∈ Q.sets β`. -/
theorem exists_banachDisk_mem_of_seq (Q : QuasiLBWeb F) (r : ℕ → ℕ) (w : ℕ → F)
    (hw : ∀ l : ℕ, ∃ N : ℕ, ∀ n ≥ N, w n ∈ Q.strandSet l (fun i ↦ r i)) :
    ∃ β : ℕ → ℕ, ∀ n : ℕ, w n ∈ Q.sets β := by
  classical
  choose N hN using hw
  let M : ℕ → ℕ := Nat.rec (N 0) fun l prev ↦ max (prev + 1) (N (l + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun l ↦ by
    change M l < max (M l + 1) (N (l + 1)); omega
  have hM_ge : ∀ l, N l ≤ M l := fun l ↦ by
    cases l with
    | zero => exact le_rfl
    | succ l => exact le_max_right _ _
  have h0_ex : ∀ n : ℕ, ∃ α₀ : ℕ → ℕ, w n ∈ Q.sets α₀ := fun n ↦
    mem_iUnion.mp (Q.iUnion_eq_univ.symm ▸ mem_univ (w n))
  let α₀ : ℕ → ℕ → ℕ := fun n ↦ (h0_ex n).choose
  have hα₀ : ∀ n : ℕ, w n ∈ Q.sets (α₀ n) := fun n ↦ (h0_ex n).choose_spec
  have htail_ex : ∀ n : ℕ, M 0 ≤ n →
      ∃ l : ℕ, M l ≤ n ∧ n < M (l + 1) ∧
        ∃ γ : ℕ → ℕ, (∀ i : Fin (l + 1), γ i = r i) ∧ w n ∈ Q.sets γ := fun n hn0 ↦ by
    have hex : ∃ k, n < M (k + 1) :=
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩
    let l : ℕ := Nat.find hex
    have hlt : n < M (l + 1) := Nat.find_spec hex
    have hle : M l ≤ n := by
      cases hl : l with
      | zero => exact hn0
      | succ j =>
        by_contra! hnot
        exact Nat.find_min hex (show j < l by omega) hnot
    obtain ⟨γ, hγ_eq, hwγ⟩ := (Q.mem_strandSet_iff l (fun i ↦ r i)).mp
      (hN l n ((hM_ge l).trans hle))
    exact ⟨l, hle, hlt, γ, hγ_eq, hwγ⟩
  let α : ℕ → ℕ → ℕ := fun n ↦
    @dite (ℕ → ℕ) (M 0 ≤ n) (Nat.decLe (M 0) n)
      (fun hn ↦ (htail_ex n hn).choose_spec.2.2.choose) (fun _ ↦ α₀ n)
  have hwα : ∀ n, w n ∈ Q.sets (α n) := fun n ↦ by
    by_cases hn : M 0 ≤ n
    · simp only [α, hn, ↓reduceDIte]
      exact (htail_ex n hn).choose_spec.2.2.choose_spec.2
    · simp only [α, hn, ↓reduceDIte]
      exact hα₀ n
  let β : ℕ → ℕ := fun m ↦ max (r m) ((Finset.range (M m + 1)).sup (fun n ↦ α n m))
  refine ⟨β, fun n ↦ Q.mono (fun m ↦ ?_) (hwα n)⟩
  rcases le_or_gt n (M m) with hnm | hmn
  · exact le_trans (Finset.le_sup (f := fun j ↦ α j m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))) (le_max_right _ _)
  · have hm0 : M 0 ≤ n := (hM_strict.monotone (Nat.zero_le m)).trans hmn.le
    have hl_gt : m < (htail_ex n hm0).choose + 1 := by
      by_contra! hle
      exact absurd ((hM_strict.monotone (show (htail_ex n hm0).choose + 1 ≤ m by omega)).trans_lt
        hmn) (not_lt.mpr (htail_ex n hm0).choose_spec.2.1.le)
    have heq : α n m = r m := by
      simp only [α, hm0, ↓reduceDIte]
      exact (htail_ex n hm0).choose_spec.2.2.choose_spec.1 ⟨m, hl_gt⟩
    exact le_trans (le_of_eq heq) (le_max_left _ _)

end QuasiLBWeb

end QuasiLBDefinitions

section ConverseEquivalence
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

private lemma reseauWeb_strand_anti (R : ReseauWeb F) (s : ℕ → ℕ) :
    Antitone (R.strand s) :=
  antitone_nat_of_succ_le (R.strand_succ_subset s)

private lemma reseauWeb_exists_strand_mem (R : ReseauWeb F) (x : F) :
    ∃ α : ℕ → ℕ, ∀ k : ℕ, x ∈ R.strand α k := by
  classical
  have h0 : ∃ n₀ : ℕ, x ∈ R.sets 0 (fun _ ↦ n₀) := by
    have hx : x ∈ ⋃ n₀ : ℕ, R.sets 0 (fun _ ↦ n₀) := R.iUnion_zero.symm ▸ mem_univ x
    exact mem_iUnion.mp hx
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), x ∈ R.sets k t →
      ∃ n : ℕ, x ∈ R.sets (k + 1) (Fin.snoc t n) := fun k t hxt ↦ by
    rw [← R.iUnion_succ k t] at hxt
    exact mem_iUnion.mp hxt
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // x ∈ R.sets k t} :=
    Nat.rec ⟨fun _ ↦ h0.choose, h0.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.1 (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec⟩
  let α : ℕ → ℕ := fun k ↦ (build k).1 (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).1 i = α i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).1 _ j.castSucc = α j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨α, fun k ↦ ?_⟩
  have hfun : (fun i : Fin (k + 1) ↦ α i) = (build k).1 := funext fun i ↦ (hbuild_eq k i).symm
  rw [R.strand_apply, hfun]; exact (build k).2

private lemma reseauWeb_insert_zero_absConvex (R : ReseauWeb F) (α : ℕ → ℕ) :
    AbsConvex ℝ (insert (0 : F) (⋂ k : ℕ, R.strand α k)) := by
  let C : Set F := ⋂ k : ℕ, R.strand α k
  have hC_abs : AbsConvex ℝ C :=
    ⟨balanced_iInter fun k ↦ (R.absConvex k _).1, convex_iInter fun k ↦ (R.absConvex k _).2⟩
  refine ⟨balanced_iff_smul_mem.mpr fun c hc x hx ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · rcases hx with rfl | hxC
    · simp
    · exact Or.inr (hC_abs.1.smul_mem hc hxC)
  · rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
    · simp
    · have h0C : (0 : F) ∈ C := mem_iInter.mpr fun k ↦
        (R.absConvex k _).1.zero_mem ⟨y, mem_iInter.mp hyC k⟩
      exact Or.inr (hC_abs.2 h0C hyC ha hb hab)
    · have h0C : (0 : F) ∈ C := mem_iInter.mpr fun k ↦
        (R.absConvex k _).1.zero_mem ⟨x, mem_iInter.mp hxC k⟩
      exact Or.inr (hC_abs.2 hxC h0C ha hb hab)
    · exact Or.inr (hC_abs.2 hxC hyC ha hb hab)

lemma reseauWeb_insert_zero_isBoundedDisk [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (R : ReseauWeb F) (hstr : R.IsStrict) (α : ℕ → ℕ) :
    IsBoundedDisk (insert (0 : F) (⋂ k : ℕ, R.strand α k)) := by
  have habs := reseauWeb_insert_zero_absConvex R α
  refine ⟨mem_insert 0 _, habs.1, habs.2, IsVonNBounded.insert 0 ?_⟩
  rw [(nhds_basis_balanced ℝ F).isVonNBounded_iff]
  rintro V ⟨hV_mem, _⟩
  by_contra hnot
  have hnot_norm : ∀ r : ℝ, ∃ c : ℝ, r ≤ ‖c‖ ∧ ¬ ((⋂ k : ℕ, R.strand α k) ⊆ c • V) := fun r ↦ by
    by_contra hr
    push Not at hr
    exact hnot (Absorbs.of_norm ⟨r, hr⟩)
  obtain ⟨lam, hlam_pos, hlam⟩ := hstr α
  choose c hc_le hc_not using fun k : ℕ ↦ hnot_norm (max 1 (lam k)⁻¹)
  have hx_ex : ∀ k : ℕ, ∃ x ∈ ⋂ j : ℕ, R.strand α j, x ∉ c k • V := fun k ↦
    not_subset.mp (hc_not k)
  choose x hx_mem hx_not using hx_ex
  have hμ_le : ∀ k, |(c k)⁻¹| ≤ lam k := fun k ↦ by
    have h1 : 1 ≤ ‖c k‖ := (le_max_left 1 (lam k)⁻¹).trans (hc_le k)
    have h2 : (lam k)⁻¹ ≤ ‖c k‖ := (le_max_right 1 (lam k)⁻¹).trans (hc_le k)
    rw [abs_inv, ← Real.norm_eq_abs]
    exact (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le h1)).mpr
      ((inv_le_iff_one_le_mul₀ (hlam_pos k)).mp h2)
  obtain ⟨v, hv_sum, _⟩ := hlam x (fun k ↦ (c k)⁻¹) (fun k ↦ mem_iInter.mp (hx_mem k) k) hμ_le
  have hsum : Summable (fun k ↦ (c k)⁻¹ • x k) := ⟨v 0, by simpa using hv_sum 0⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_mem hV_mem)
  have hcK0 : c K ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_left 1 _).trans (hc_le K)))
  exact hx_not K ⟨(c K)⁻¹ • x K, hK K le_rfl, smul_inv_smul₀ hcK0 (x K)⟩

lemma reseauWeb_insert_zero_completeSpace [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] (R : ReseauWeb F) (hstr : R.IsStrict) (α : ℕ → ℕ) :
    let _ : IsBoundedDisk (insert (0 : F) (⋂ k : ℕ, R.strand α k)) :=
      reseauWeb_insert_zero_isBoundedDisk R hstr α
    CompleteSpace (DiskSpan (insert (0 : F) (⋂ k : ℕ, R.strand α k))) := by
  let _ : IsBoundedDisk (insert (0 : F) (⋂ k : ℕ, R.strand α k)) :=
    reseauWeb_insert_zero_isBoundedDisk R hstr α
  let A : Set F := insert (0 : F) (⋂ k : ℕ, R.strand α k)
  by_cases hC_empty : (⋂ k : ℕ, R.strand α k) = ∅
  · have hA_eq : A = {(0 : F)} := by simp only [A, hC_empty, insert_empty_eq]
    refine Metric.complete_of_cauchySeq_tendsto fun u _ ↦ ⟨0, tendsto_const_nhds.congr' ?_⟩
    refine Eventually.of_forall fun n ↦ DiskSpan.ext ?_
    have hmem := DiskSpan.coe_mem A (u n)
    have hspan0 : Submodule.span ℝ A = ⊥ := by
      rw [hA_eq, Submodule.span_singleton_eq_bot]
    have hzero : (u n : F) = 0 := (Submodule.mem_bot ℝ).mp (hspan0 ▸ hmem)
    exact hzero.symm
  · obtain ⟨y₀, hy₀⟩ := nonempty_iff_ne_empty.mpr hC_empty
    have h0C : (0 : F) ∈ ⋂ k : ℕ, R.strand α k := mem_iInter.mpr fun k ↦
      (R.absConvex k _).1.zero_mem ⟨y₀, mem_iInter.mp hy₀ k⟩
    have hA_eq : A = ⋂ k : ℕ, R.strand α k := insert_eq_of_mem h0C
    obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hstr α
    let lam : ℕ → ℝ := fun k ↦ min (lam₀ k) 1
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ lt_min (hlam₀_pos k) zero_lt_one
    have hlam_le_one : ∀ k, lam k ≤ 1 := fun k ↦ min_le_right _ _
    have hlam_le_lam₀ : ∀ k, lam k ≤ lam₀ k := fun k ↦ min_le_left _ _
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    let N_of : ℕ → ℕ := fun n ↦
      (Metric.cauchySeq_iff.mp hu (lam n / 2 ^ (n + 4))
        (div_pos (hlam_pos n) (by positivity))).choose
    have hN_spec : ∀ n m k, N_of n ≤ m → N_of n ≤ k →
        dist (u m) (u k) < lam n / 2 ^ (n + 4) := fun n m k hm hk ↦
      (Metric.cauchySeq_iff.mp hu (lam n / 2 ^ (n + 4))
        (div_pos (hlam_pos n) (by positivity))).choose_spec m hm k hk
    let φ : ℕ → ℕ := Nat.rec (N_of 0) fun n prev ↦ max (prev + 1) (N_of (n + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
      change φ n < max (φ n + 1) (N_of (n + 1)); omega
    have hφ_ge : ∀ n, N_of n ≤ φ n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _
    have hφ_fast : ∀ n, dist (u (φ n)) (u (φ (n + 1))) ≤ lam n / 2 ^ (n + 4) := fun n ↦
      (hN_spec n (φ n) (φ (n + 1)) (hφ_ge n)
        ((hφ_ge n).trans (hφ_strict (Nat.lt_succ_self n)).le)).le
    let v : ℕ → DiskSpan A := fun n ↦ u (φ (n + 1)) - u (φ n)
    have hv_lt : ∀ n, ‖v n‖ < lam n / 2 ^ (n + 3) := fun n ↦ by
      have h1 : dist (u (φ n)) (u (φ (n + 1))) ≤ lam n / 2 ^ (n + 4) := hφ_fast n
      rw [dist_comm, dist_eq_norm] at h1
      have hpos : 0 < lam n / 2 ^ (n + 3) :=
        div_pos (hlam_pos n) (by positivity : (0 : ℝ) < 2 ^ (n + 3))
      have h2 : lam n / 2 ^ (n + 4) < lam n / 2 ^ (n + 3) := by
        have hpow : (2 : ℝ) ^ (n + 4) = (2 : ℝ) ^ (n + 3) * 2 := by ring
        rw [hpow, ← div_div]
        exact div_two_lt_of_pos hpos
      exact h1.trans_lt h2
    have ha_ex : ∀ n : ℕ, ∃ a ∈ A, (lam n / 2 ^ (n + 3)) • a = (v n : F) := fun n ↦
      DiskSpan.norm_lt_imp_mem_smul (hv_lt n)
    choose a haA ha_eq using ha_ex
    have ha_strand : ∀ n k, a n ∈ R.strand α k := fun n k ↦
      mem_iInter.mp (hA_eq ▸ haA n) k
    have hs_ex : ∀ p : ℕ, ∃ s : F,
        HasSum (fun r : ℕ ↦ ((2 : ℝ) ^ (p + 1) * (lam (p + r) / 2 ^ (p + r + 3))) • a (p + r)) s ∧
          s ∈ R.strand α p := fun p ↦ by
      let μ : ℕ → ℝ := fun n ↦
        if n < p then 0 else (2 : ℝ) ^ (p + 1) * (lam n / 2 ^ (n + 3))
      have hμ_le : ∀ n, |μ n| ≤ lam₀ n := fun n ↦ by
        by_cases hn : n < p
        · simp [μ, hn, (hlam₀_pos n).le]
        · simp only [μ, hn, ↓reduceIte]
          have hnonneg : 0 ≤ (2 : ℝ) ^ (p + 1) * (lam n / 2 ^ (n + 3)) :=
            mul_nonneg (by positivity) (div_nonneg (hlam_pos n).le (by positivity))
          rw [abs_of_nonneg hnonneg]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
          have hfrac : (2 : ℝ) ^ (p + 1) / 2 ^ (p + d + 3) ≤ 1 := by
            have hpow : (2 : ℝ) ^ (p + d + 3) = (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (d + 2) := by ring
            rw [hpow, div_mul_cancel_left₀ (by positivity)]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          calc (2 : ℝ) ^ (p + 1) * (lam (p + d) / 2 ^ (p + d + 3))
              = lam (p + d) * ((2 : ℝ) ^ (p + 1) / 2 ^ (p + d + 3)) := by ring
            _ ≤ lam (p + d) * 1 := mul_le_mul_of_nonneg_left hfrac (hlam_pos _).le
            _ = lam (p + d) := mul_one _
            _ ≤ lam₀ (p + d) := hlam_le_lam₀ _
      obtain ⟨w, hw_sum, hw_mem⟩ := hlam₀ a μ (fun k ↦ ha_strand k k) hμ_le
      refine ⟨w p, ?_, hw_mem p⟩
      refine (hw_sum p).congr_fun fun r ↦ ?_
      have hge : ¬ (p + r < p) := by omega
      simp [μ, hge]
    choose s hs_sum hs_mem using hs_ex
    have hv_full : HasSum (fun n : ℕ ↦ (v n : F)) ((1 / 2 : ℝ) • s 0) := by
      have h0 := (hs_sum 0).const_smul (1 / 2 : ℝ)
      refine h0.congr_fun fun r ↦ ?_
      simp only [zero_add]
      rw [← smul_smul, ← ha_eq r, smul_smul, smul_smul]
      congr 1; ring
    let S : F := (1 / 2 : ℝ) • s 0
    have hv_full' : HasSum (fun n : ℕ ↦ (v n : F)) S := hv_full
    have hrem_sum : ∀ p : ℕ,
        HasSum (fun r : ℕ ↦ (v (p + r) : F)) (S - ∑ j ∈ Finset.range p, (v j : F)) := fun p ↦ by
      have heq : S = (S - ∑ j ∈ Finset.range p, (v j : F)) +
          ∑ j ∈ Finset.range p, (v j : F) := (sub_add_cancel S _).symm
      exact ((hasSum_nat_add_iff p).mpr (heq ▸ hv_full')).congr_fun fun r ↦ by rw [add_comm p r]
    have hrem_scaled : ∀ p : ℕ,
        (2 : ℝ) ^ (p + 1) • (S - ∑ j ∈ Finset.range p, (v j : F)) = s p := fun p ↦ by
      have h1 : HasSum (fun r : ℕ ↦ (2 : ℝ) ^ (p + 1) • (v (p + r) : F))
          ((2 : ℝ) ^ (p + 1) • (S - ∑ j ∈ Finset.range p, (v j : F))) :=
        (hrem_sum p).const_smul ((2 : ℝ) ^ (p + 1))
      have h2 : HasSum (fun r : ℕ ↦ (2 : ℝ) ^ (p + 1) • (v (p + r) : F)) (s p) := by
        refine (hs_sum p).congr_fun fun r ↦ ?_
        rw [← ha_eq (p + r), ← mul_smul]
      exact h1.unique h2
    have hrem_mem_A : ∀ p : ℕ, (2 : ℝ) ^ p • (S - ∑ j ∈ Finset.range p, (v j : F)) ∈ A :=
      fun p ↦ (Set.ext_iff.mp hA_eq _).mpr (mem_iInter.mpr fun k ↦ by
        rcases le_or_gt k p with hkp | hpk
        · have hsub : R.strand α p ⊆ R.strand α k := reseauWeb_strand_anti R α hkp
          have hsp : s p ∈ R.strand α k := hsub (hs_mem p)
          have heq : (2 : ℝ) ^ p • (S - ∑ j ∈ Finset.range p, (v j : F)) =
              (1 / 2 : ℝ) • s p := by
            rw [← hrem_scaled p, smul_smul, pow_succ']
            congr 1; ring
          rw [heq]
          exact (R.absConvex k _).1.smul_mem (by norm_num) hsp
        · have hdecomp : (2 : ℝ) ^ p • (S - ∑ j ∈ Finset.range p, (v j : F)) =
              (1 / 2 : ℝ) ^ (k - p + 1) • s k +
                ∑ j ∈ Finset.range (k - p),
                  ((1 / 2 : ℝ) ^ (j + 3) * lam (p + j)) • a (p + j) := by
            have hsum_split : ∑ j ∈ Finset.range k, (v j : F) =
                (∑ j ∈ Finset.range p, (v j : F)) +
                  ∑ j ∈ Finset.range (k - p), (v (p + j) : F) := by
              have hk_eq : k = p + (k - p) := by omega
              conv_lhs => rw [hk_eq, Finset.sum_range_add]
            have hS_split : S - ∑ j ∈ Finset.range p, (v j : F) =
                (S - ∑ j ∈ Finset.range k, (v j : F)) +
                  ∑ j ∈ Finset.range (k - p), (v (p + j) : F) := by
              rw [hsum_split]; abel
            rw [hS_split, smul_add, Finset.smul_sum]
            congr 1
            · have hk1 : (2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (k - p + 1) * (2 : ℝ) ^ (k + 1) := by
                have hk_eq : k + 1 = p + (k - p + 1) := by omega
                rw [hk_eq, one_div_pow]; field_simp; ring
              rw [hk1, mul_smul, hrem_scaled k]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← smul_smul, ← ha_eq (p + j), smul_smul, smul_smul]
              congr 1
              rw [one_div_pow]; field_simp; ring
          have hconv : ∀ m : ℕ,
              (1 / 2 : ℝ) ^ (k - p + 1) • s k +
                ∑ j ∈ Finset.range m,
                  ((1 / 2 : ℝ) ^ (j + 3) * lam (p + j)) • a (p + j) ∈ R.strand α k := by
            intro m
            have h0_mem : (0 : F) ∈ R.strand α k := mem_iInter.mp h0C k
            let c : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) * lam (p + j)
            have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦
              mul_nonneg (pow_nonneg (by norm_num) _) (hlam_pos _).le
            have hc_sum_le : ∑ j ∈ Finset.range m, c j ≤ 1 := by
              have hle : ∑ j ∈ Finset.range m, c j ≤
                  ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_of_le_one_right (by positivity) (hlam_le_one (p + j))
              have hgeom : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) =
                  1 - (1 / 2 : ℝ) ^ m := by
                have hpow : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) =
                    fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
                  ext j; ring
                rw [hpow, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
                ring
              linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
            let rem : ℝ := 1 - ∑ j ∈ Finset.range m, c j
            have hrem_nonneg : 0 ≤ rem := sub_nonneg.mpr hc_sum_le
            have hsum_mem : ∑ j ∈ Finset.range m, c j • a (p + j) ∈ R.strand α k := by
              let f : Option ℕ → F := Option.elim' 0 (fun j ↦ a (p + j))
              let w : Option ℕ → ℝ := Option.elim' rem c
              let S_opt : Finset (Option ℕ) :=
                insert none ((Finset.range m).image some)
              have hw_nonneg : ∀ i ∈ S_opt, 0 ≤ w i := by
                rintro (rfl | j) hj
                · exact hrem_nonneg
                · exact hc_nonneg j
              have hw_sum : ∑ i ∈ S_opt, w i = 1 := by
                rw [Finset.sum_insert (by simp),
                  Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
                simp [w, rem]
              have hf_mem : ∀ i ∈ S_opt, f i ∈ R.strand α k := by
                rintro (rfl | j) _
                · exact h0_mem
                · exact ha_strand (p + j) k
              have hmem := (R.absConvex k _).2.sum_mem hw_nonneg hw_sum hf_mem
              rw [Finset.sum_insert (by simp),
                Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at hmem
              simpa [f, w] using hmem
            have hs_scaled : (1 / 2 : ℝ) ^ (k - p) • s k ∈ R.strand α k := by
              refine (R.absConvex k _).1.smul_mem ?_ (hs_mem k)
              rw [Real.norm_of_nonneg (by positivity)]
              exact pow_le_one₀ (by positivity) (by norm_num)
            have hsum_half : (1 / 2 : ℝ) • ∑ j ∈ Finset.range m, c j • a (p + j) ∈
                R.strand α k :=
              (R.absConvex k _).1.smul_mem (by norm_num) hsum_mem
            have hmid := (R.absConvex k _).2 hs_scaled hsum_half
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            have hEq : (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ (k - p) • s k) +
                (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ∑ j ∈ Finset.range m, c j • a (p + j)) =
                (1 / 2 : ℝ) ^ (k - p + 1) • s k +
                  ∑ j ∈ Finset.range m,
                    ((1 / 2 : ℝ) ^ (j + 3) * lam (p + j)) • a (p + j) := by
              rw [smul_smul, smul_smul, Finset.smul_sum]
              congr 1
              · rw [pow_succ']
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [smul_smul]
                congr 1; dsimp [c]; ring
            rwa [hEq] at hmid
          rw [hdecomp]
          exact hconv (k - p))
    have hS_span : S ∈ Submodule.span ℝ A := by
      have h0 := hrem_mem_A 0
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_smul] at h0
      exact Submodule.subset_span h0
    let S_span : DiskSpan A := DiskSpan.ofMem A hS_span
    have hsub_tendsto : Tendsto (fun p : ℕ ↦ ∑ j ∈ Finset.range p, v j) atTop (𝓝 S_span) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ p : ℕ, ‖(∑ j ∈ Finset.range p, v j) - S_span‖ ≤ (1 / 2 : ℝ) ^ p :=
        fun p ↦ by
          rw [norm_sub_rev]
          have hmem_scaled :
              (((2 : ℝ) ^ p • (S_span - ∑ j ∈ Finset.range p, v j) : DiskSpan A) : F) ∈ A := by
            simpa [S_span] using hrem_mem_A p
          have hnorm1 : ‖(2 : ℝ) ^ p • (S_span - ∑ j ∈ Finset.range p, v j)‖ ≤ 1 :=
            DiskSpan.norm_le_one_of_mem hmem_scaled
          rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm1
          rw [one_div, inv_pow]
          simpa using (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)).mpr hnorm1
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    have hphi_eq : ∀ p : ℕ, u (φ p) = u (φ 0) + ∑ j ∈ Finset.range p, v j := fun p ↦ by
      induction p with
      | zero => rw [Finset.range_zero, Finset.sum_empty, add_zero]
      | succ p ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        dsimp [v]; abel
    have hphi_lim : Tendsto (fun p : ℕ ↦ u (φ p)) atTop (𝓝 (u (φ 0) + S_span)) := by
      have hphi_fun : (fun p : ℕ ↦ u (φ p)) =
          fun p : ℕ ↦ u (φ 0) + ∑ j ∈ Finset.range p, v j := funext hphi_eq
      rw [hphi_fun]
      exact tendsto_const_nhds.add hsub_tendsto
    exact ⟨u (φ 0) + S_span,
      tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop hphi_lim⟩

/-- Canonical quasi-(LB) representation constructed from an ordered strict De Wilde réseaux web
in a Hausdorff real TVS with continuous scalar multiplication (`[QLB, 4.1]`). -/
@[expose] def ReseauWeb.toQuasiLBWeb [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    (R : ReseauWeb F) (hord : R.IsOrdered) (hstr : R.IsStrict) : QuasiLBWeb F where
  sets α := insert (0 : F) (⋂ k : ℕ, R.strand α k)
  banachDisk α :=
    { toIsBoundedDisk := reseauWeb_insert_zero_isBoundedDisk R hstr α
      completeSpace := reseauWeb_insert_zero_completeSpace R hstr α }
  iUnion_eq_univ := by
    ext x
    simp only [mem_iUnion, mem_insert_iff, mem_iInter, mem_univ, iff_true]
    obtain ⟨α, hα⟩ := reseauWeb_exists_strand_mem R x
    exact ⟨α, Or.inr hα⟩
  mono α β hab := by
    refine insert_subset_insert (iInter_mono fun k ↦ ?_)
    exact hord k (fun i ↦ α i) (fun i ↦ β i) (fun i ↦ hab i)

/-- **Valdivia's Equivalence (`[QLB, 4.1, p. 153]`)**: a Hausdorff real topological vector space
with continuous scalar multiplication is a quasi-(LB) space iff it admits an ordered strict De Wilde
réseaux web. -/
theorem isQuasiLB_iff_exists_strict_reseauWeb [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] :
    IsQuasiLB F ↔ ∃ R : ReseauWeb F, R.IsOrdered ∧ R.IsStrict := by
  refine ⟨fun ⟨⟨Q⟩⟩ ↦ ⟨Q.toReseauWeb, Q.toReseauWeb_isOrdered, Q.toReseauWeb_isStrict⟩, ?_⟩
  rintro ⟨R, hord, hstr⟩
  exact ⟨⟨ReseauWeb.toQuasiLBWeb R hord hstr⟩⟩

private lemma fin_snoc_castLE {k : ℕ} (t : Fin (k + 1) → ℕ) (n : ℕ)
    {m : ℕ} (hm : m ≤ k + 1) (i : Fin m) :
    Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by have := i.isLt; omega⟩ =
      t ⟨i.1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt
  have hcast : (⟨i.1, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
  rw [hcast, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]

/-- Ordered strict De Wilde réseaux web constructed from an ordered tight Robertson web
(`[WR, p. 725]`). -/
@[expose] noncomputable def RobertsonWeb.toReseauWeb (W : RobertsonWeb F) (hord : W.IsOrdered) :
    ReseauWeb F where
  sets k t := ⋂ j : Fin (k + 1),
    (∏ i : Fin (j.1 + 1), ((t ⟨i.1, by omega⟩ : ℝ) + 1)) •
      W.sets j.1 (fun i : Fin (j.1 + 1) ↦ t ⟨i.1, by omega⟩)
  absConvex k t :=
    ⟨balanced_iInter fun j ↦ (W.absConvex j.1 _).1.smul _,
      convex_iInter fun j ↦ (W.absConvex j.1 _).2.smul _⟩
  iUnion_zero := eq_univ_of_forall fun x ↦ by
    obtain ⟨r, _, hr⟩ := (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) x (mem_univ x)
    obtain ⟨m, hm⟩ := exists_nat_ge r
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨y, hy, hyx⟩ := hr ((m : ℝ) + 1) (by simp [abs_of_pos hm_pos]; linarith)
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
    let n : ℕ := max m n₀
    refine mem_iUnion.mpr ⟨n, mem_iInter.mpr fun j ↦ ?_⟩
    fin_cases j
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hratio_le : ‖(((m : ℝ) + 1) / ((n : ℝ) + 1))‖ ≤ 1 := by
      rw [norm_div, Real.norm_of_nonneg hm_pos.le, Real.norm_of_nonneg hn_pos.le]
      exact (div_le_one hn_pos).mpr (by exact_mod_cast Nat.add_le_add_right (le_max_left m n₀) 1)
    have hmem : (((m : ℝ) + 1) / ((n : ℝ) + 1)) • y ∈ W.sets 0 (fun _ ↦ n) :=
      (W.absConvex 0 _).1.smul_mem hratio_le
        (hord 0 (fun _ ↦ n₀) (fun _ ↦ n) (fun _ ↦ le_max_right m n₀) hn₀)
    have hfun : (fun i : Fin ((0 : Fin 1).1 + 1) ↦ (fun _ : Fin 1 ↦ n) ⟨i.1, by omega⟩) =
        fun _ : Fin 1 ↦ n := rfl
    refine ⟨(((m : ℝ) + 1) / ((n : ℝ) + 1)) • y, ?_, ?_⟩
    · rw [← hfun] at hmem; exact hmem
    · have hyx' : ((m : ℝ) + 1) • y = x := hyx
      dsimp only
      simp only [Finset.prod_const, Finset.card_fin, zero_add, pow_one]
      rw [smul_smul, mul_div_cancel₀ _ hn_pos.ne', hyx']
  iUnion_succ k t := by
    refine subset_antisymm ?_ ?_
    · refine iUnion_subset fun n x hx ↦ mem_iInter.mpr fun j ↦ ?_
      have hj := mem_iInter.mp hx j.castSucc
      have hj_le : j.castSucc.1 + 1 ≤ k + 1 := Nat.succ_le_of_lt j.isLt
      have hfun : (fun i : Fin (j.castSucc.1 + 1) ↦
          Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩) =
          fun i : Fin (j.1 + 1) ↦ t ⟨i.1, by omega⟩ :=
        funext fun i ↦ fin_snoc_castLE t n hj_le i
      have hprod : (∏ i : Fin (j.castSucc.1 + 1),
          ((Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩ : ℝ) + 1)) =
          ∏ i : Fin (j.1 + 1), ((t ⟨i.1, by omega⟩ : ℝ) + 1) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [fin_snoc_castLE t n hj_le i]
      rcases hj with ⟨w, hw, hwx⟩
      refine ⟨w, ?_, ?_⟩
      · rw [← hfun]; exact hw
      · dsimp only at hwx ⊢; rwa [← hprod]
    · intro x hx
      have hlast := mem_iInter.mp hx (Fin.last k)
      have hfun_last : (fun i : Fin ((Fin.last k).1 + 1) ↦ t ⟨i.1, by omega⟩) = t := rfl
      have hprod_last : (∏ i : Fin ((Fin.last k).1 + 1), ((t ⟨i.1, by omega⟩ : ℝ) + 1)) =
          ∏ i : Fin (k + 1), ((t i : ℝ) + 1) := rfl
      rcases hlast with ⟨w, hw, hwx⟩
      have hw' : w ∈ W.sets k t := hfun_last ▸ hw
      have hwx' : (∏ i : Fin (k + 1), ((t i : ℝ) + 1)) • w = x := hprod_last ▸ hwx
      obtain ⟨r, _, hr⟩ := W.absorbsIn_succ k t w hw'
      obtain ⟨m, hm⟩ := exists_nat_ge r
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      obtain ⟨y, hy, hyw⟩ := hr ((m : ℝ) + 1) (by simp [abs_of_pos hm_pos]; linarith)
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      let n : ℕ := max m n₀
      refine mem_iUnion.mpr ⟨n, mem_iInter.mpr fun j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hratio_le : ‖(((m : ℝ) + 1) / ((n : ℝ) + 1))‖ ≤ 1 := by
          rw [norm_div, Real.norm_of_nonneg hm_pos.le, Real.norm_of_nonneg hn_pos.le]
          exact (div_le_one hn_pos).mpr
            (by exact_mod_cast Nat.add_le_add_right (le_max_left m n₀) 1)
        have hord_n : ∀ i : Fin (k + 2),
            Fin.snoc (α := fun _ ↦ ℕ) t n₀ i ≤ Fin.snoc (α := fun _ ↦ ℕ) t n i := fun i ↦ by
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ)]
            exact le_max_right m n₀
          | cast i₀ => simp
        have hy_mem : (((m : ℝ) + 1) / ((n : ℝ) + 1)) • y ∈ W.sets (k + 1) (Fin.snoc t n) :=
          (W.absConvex (k + 1) _).1.smul_mem hratio_le (hord (k + 1) _ _ hord_n hn₀)
        let P : ℝ := ∏ i : Fin (k + 1), ((t i : ℝ) + 1)
        have hP_eq : (∏ i : Fin (k + 2), ((Fin.snoc (α := fun _ ↦ ℕ) t n i : ℝ) + 1)) =
            P * ((n : ℝ) + 1) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · exact Finset.prod_congr rfl fun i _ ↦ by simp
          · simp
        have hfun_snoc : (fun i : Fin ((Fin.last (k + 1)).1 + 1) ↦
            Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩) = Fin.snoc t n := rfl
        have hprod_snoc : (∏ i : Fin ((Fin.last (k + 1)).1 + 1),
            ((Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩ : ℝ) + 1)) =
            P * ((n : ℝ) + 1) := hP_eq
        refine ⟨(((m : ℝ) + 1) / ((n : ℝ) + 1)) • y, ?_, ?_⟩
        · rw [← hfun_snoc] at hy_mem; exact hy_mem
        · have hyw' : ((m : ℝ) + 1) • y = w := hyw
          dsimp only
          rw [hprod_snoc, smul_smul, mul_assoc, mul_div_cancel₀ _ hn_pos.ne', ← smul_smul,
            hyw', hwx']
      · have hj := mem_iInter.mp hx j₀
        have hj₀_le : j₀.castSucc.1 + 1 ≤ k + 1 := Nat.succ_le_of_lt j₀.isLt
        have hfun : (fun i : Fin (j₀.castSucc.1 + 1) ↦
            Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩) =
            fun i : Fin (j₀.1 + 1) ↦ t ⟨i.1, by omega⟩ :=
          funext fun i ↦ fin_snoc_castLE t n hj₀_le i
        have hprod : (∏ i : Fin (j₀.castSucc.1 + 1),
            ((Fin.snoc (α := fun _ ↦ ℕ) t n ⟨i.1, by omega⟩ : ℝ) + 1)) =
            ∏ i : Fin (j₀.1 + 1), ((t ⟨i.1, by omega⟩ : ℝ) + 1) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [fin_snoc_castLE t n hj₀_le i]
        rcases hj with ⟨z, hz, hzx⟩
        refine ⟨z, ?_, ?_⟩
        · rw [hfun]; exact hz
        · dsimp only at hzx ⊢; rwa [hprod]

/-- `RobertsonWeb.toReseauWeb W hord` is an ordered De Wilde réseaux web (`[WR, p. 725]`). -/
theorem RobertsonWeb.toReseauWeb_isOrdered {W : RobertsonWeb F} (hord : W.IsOrdered) :
    (RobertsonWeb.toReseauWeb W hord).IsOrdered := by
  intro k r s hrs x hx
  change x ∈ ⋂ j : Fin (k + 1), _
  refine mem_iInter.mpr fun j ↦ ?_
  have hxj : x ∈ ⋂ j' : Fin (k + 1), _ := hx
  rcases mem_iInter.mp hxj j with ⟨w, hw, hwx⟩
  let Pr : ℝ := ∏ i : Fin (j.1 + 1), ((r ⟨i.1, by omega⟩ : ℝ) + 1)
  let Ps : ℝ := ∏ i : Fin (j.1 + 1), ((s ⟨i.1, by omega⟩ : ℝ) + 1)
  have hPr_pos : 0 < Pr := Finset.prod_pos fun i _ ↦ by positivity
  have hPs_pos : 0 < Ps := Finset.prod_pos fun i _ ↦ by positivity
  have hPr_le : Pr ≤ Ps := by
    dsimp only [Pr, Ps]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun i _ ↦ by exact_mod_cast Nat.add_le_add_right (hrs _) 1)
  have hratio_le : ‖Pr / Ps‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg hPr_pos.le, Real.norm_of_nonneg hPs_pos.le]
    exact (div_le_one hPs_pos).mpr hPr_le
  have hw_mem : (Pr / Ps) • w ∈ W.sets j.1 (fun i : Fin (j.1 + 1) ↦ s ⟨i.1, by omega⟩) :=
    (W.absConvex j.1 _).1.smul_mem hratio_le (hord j.1 _ _ (fun i ↦ hrs _) hw)
  refine ⟨(Pr / Ps) • w, hw_mem, ?_⟩
  have hwx' : Pr • w = x := hwx
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ hPs_pos.ne', hwx']

private lemma robertsonWeb_tight_tail_mem [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {W : RobertsonWeb F} (hW : W.IsTight) (s : ℕ → ℕ) (y : ℕ → F) (hy : ∀ k, y k ∈ W.strand s k)
    (ξ : ℕ → ℝ) (hξ : ∀ k, |ξ k| ≤ 1 / 8) (p : ℕ) :
    ∃ w : F, HasSum (fun r : ℕ ↦ ξ (p + r) • y (p + r)) w ∧ w ∈ W.strand s p := by
  let z : ℕ → F := fun k ↦ (4 * ξ (k + 2)) • y (k + 2)
  have hz_mem : ∀ k, z k ∈ W.strand s k := fun k ↦ by
    rcases W.strand_add_subset_pow_half_smul s k 2 (hy (k + 2)) with ⟨u, hu, huy⟩
    have hz_eq : z k = ((4 * ξ (k + 2)) * (1 / 2 : ℝ) ^ 2) • u := by
      dsimp [z]; rw [← huy, smul_smul]
    rw [hz_eq]
    refine (W.absConvex k _).1.smul_mem ?_ hu
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 2), Real.norm_eq_abs]
    linarith [hξ (k + 2)]
  obtain ⟨v, hv_sum, hv_tight⟩ := hW s z hz_mem
  let full : F := ξ 0 • y 0 + (ξ 1 • y 1 + (1 / 4 : ℝ) • v 0)
  have hfull_sum : HasSum (fun k : ℕ ↦ ξ k • y k) full := by
    have htail : HasSum (fun n : ℕ ↦ ξ (n + 2) • y (n + 2)) ((1 / 4 : ℝ) • v 0) := by
      refine ((hv_sum 0).const_smul (1 / 4 : ℝ)).congr_fun fun r ↦ ?_
      dsimp [z]
      rw [zero_add, smul_smul]
      congr 1; ring
    have heq : (1 / 4 : ℝ) • v 0 + ∑ i ∈ Finset.range 2, ξ i • y i = full := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, full]
      abel
    exact heq ▸ (hasSum_nat_add_iff 2).mp htail
  let out : F := full - ∑ j ∈ Finset.range p, ξ j • y j
  have hout_sum : HasSum (fun r : ℕ ↦ ξ (p + r) • y (p + r)) out := by
    have heq : full = out + ∑ i ∈ Finset.range p, ξ i • y i := (sub_add_cancel full _).symm
    exact ((hasSum_nat_add_iff p).mpr (heq ▸ hfull_sum)).congr_fun fun r ↦ by rw [add_comm p r]
  have hout2_sum : HasSum (fun r : ℕ ↦ ξ (p + 2 + r) • y (p + 2 + r))
      (full - ∑ j ∈ Finset.range (p + 2), ξ j • y j) := by
    have heq : full = (full - ∑ j ∈ Finset.range (p + 2), ξ j • y j) +
        ∑ i ∈ Finset.range (p + 2), ξ i • y i := (sub_add_cancel full _).symm
    exact ((hasSum_nat_add_iff (p + 2)).mpr (heq ▸ hfull_sum)).congr_fun fun r ↦ by
      rw [add_comm (p + 2) r]
  have hmatch : HasSum (fun r : ℕ ↦ (1 / 4 : ℝ) • z (p + r))
      (full - ∑ j ∈ Finset.range (p + 2), ξ j • y j) := by
    refine hout2_sum.congr_fun fun r ↦ ?_
    dsimp [z]
    rw [smul_smul, show p + r + 2 = p + 2 + r by omega]
    congr 1; ring
  have hout2_eq : full - ∑ j ∈ Finset.range (p + 2), ξ j • y j = (1 / 4 : ℝ) • v p :=
    hmatch.unique ((hv_sum p).const_smul (1 / 4 : ℝ))
  have hv_split1 : v p = z p + v (p + 1) := by
    have hsub : v p = (v p - z p) + ∑ i ∈ Finset.range 1, z (p + i) := by
      simp [sub_add_cancel]
    have h1 := (hasSum_nat_add_iff 1).mpr (hsub ▸ hv_sum p)
    have h2 : HasSum (fun r ↦ z (p + 1 + r)) (v p - z p) :=
      h1.congr_fun fun r ↦ by rw [add_comm r 1, ← add_assoc]
    exact eq_add_of_sub_eq' (h2.unique (hv_sum (p + 1)))
  have hv_split2 : v (p + 1) = z (p + 1) + v (p + 2) := by
    have hsub : v (p + 1) = (v (p + 1) - z (p + 1)) + ∑ i ∈ Finset.range 1, z (p + 1 + i) := by
      simp [sub_add_cancel]
    have h1 := (hasSum_nat_add_iff 1).mpr (hsub ▸ hv_sum (p + 1))
    have h2 : HasSum (fun r ↦ z (p + 2 + r)) (v (p + 1) - z (p + 1)) :=
      h1.congr_fun fun r ↦ by rw [add_comm r 1, ← add_assoc]
    exact eq_add_of_sub_eq' (h2.unique (hv_sum (p + 2)))
  have hout_decomp : out = ξ p • y p + ξ (p + 1) • y (p + 1) +
      ((1 / 4 : ℝ) • z p + (1 / 4 : ℝ) • z (p + 1) + (1 / 4 : ℝ) • v (p + 2)) := by
    have hsum_p2 : ∑ j ∈ Finset.range (p + 2), ξ j • y j =
        (∑ j ∈ Finset.range p, ξ j • y j) + ξ p • y p + ξ (p + 1) • y (p + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hout_p : out = ξ p • y p + ξ (p + 1) • y (p + 1) +
        (full - ∑ j ∈ Finset.range (p + 2), ξ j • y j) := by
      dsimp [out]; rw [hsum_p2]; abel
    rw [hout_p, hout2_eq, hv_split1, hv_split2, smul_add, smul_add]
    abel
  have hp0 : (8 * ξ p) • y p ∈ W.strand s p := by
    refine (W.absConvex p _).1.smul_mem ?_ (hy p)
    rw [norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
    linarith [hξ p]
  have hp1 : (16 * ξ (p + 1)) • y (p + 1) ∈ W.strand s p := by
    rcases W.strand_succ_subset_half_smul s p (hy (p + 1)) with ⟨u, hu, huy⟩
    rw [show (16 * ξ (p + 1)) • y (p + 1) = (8 * ξ (p + 1)) • u by rw [← huy, smul_smul]; ring_nf]
    refine (W.absConvex p _).1.smul_mem ?_ hu
    rw [norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
    linarith [hξ (p + 1)]
  have hzp1 : z (p + 1) ∈ W.strand s p := by
    rcases W.strand_succ_subset_half_smul s p (hz_mem (p + 1)) with ⟨u, hu, hzu⟩
    exact hzu ▸ (W.absConvex p _).1.smul_mem (by norm_num) hu
  have h0_mem : (0 : F) ∈ W.strand s p := (W.absConvex p _).1.zero_mem ⟨y p, hy p⟩
  let f : Fin 6 → F := ![((8 * ξ p) • y p), ((16 * ξ (p + 1)) • y (p + 1)),
    z p, z (p + 1), v (p + 2), 0]
  let w : Fin 6 → ℝ := ![1 / 8, 1 / 16, 1 / 4, 1 / 4, 1 / 4, 1 / 16]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 6)), w i = 1 := by
    simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Finset.sum_singleton, w]
    norm_num
  have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin 6)), f i ∈ W.sets p (fun i ↦ s i) := fun i _ ↦ by
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hz_mem p
    · exact hzp1
    · exact hv_tight p
    · exact h0_mem
  have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 6)), w i • f i ∈ W.sets p (fun i ↦ s i) :=
    (W.absConvex p (fun i ↦ s i)).2.sum_mem hw_nonneg hw_sum hf_mem
  have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin 6)), w i • f i = out := by
    simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, w, f, smul_zero,
      add_zero, smul_smul]
    have h1 : (1 / 8 : ℝ) * (8 * ξ p) = ξ p := by ring
    have h2 : (1 / 16 : ℝ) * (16 * ξ (p + 1)) = ξ (p + 1) := by ring
    rw [hout_decomp, h1, h2]
    abel
  exact ⟨out, hout_sum, hsum_eq ▸ hcomb⟩

/-- A tight Robertson web yields a strict De Wilde réseaux web (`[WR, p. 725]`). -/
theorem RobertsonWeb.IsTight.toReseauWeb_isStrict [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] {W : RobertsonWeb F} (hord : W.IsOrdered) (htight : W.IsTight) :
    (RobertsonWeb.toReseauWeb W hord).IsStrict := by
  classical
  intro s
  let P : ℕ → ℝ := fun k ↦ ∏ i : Fin (k + 1), ((s i : ℝ) + 1)
  have hP_pos : ∀ k, 0 < P k := fun k ↦ Finset.prod_pos fun i _ ↦ by positivity
  have hP_ge_one : ∀ k, 1 ≤ P k := fun k ↦ by
    dsimp only [P]
    exact Finset.one_le_prod₀ fun i _ ↦ by simp
  refine ⟨fun k ↦ (1 / 8 : ℝ) * (P k)⁻¹, fun k ↦ by positivity, fun x μ hx hμ ↦ ?_⟩
  have hy_ex : ∀ k : ℕ, ∃ y ∈ W.strand s k, P k • y = x k := fun k ↦ by
    have hxk : x k ∈ ⋂ j : Fin (k + 1), _ := hx k
    rcases mem_iInter.mp hxk (Fin.last k) with ⟨y, hy, hyx⟩
    exact ⟨y, hy, hyx⟩
  choose y hy_mem hyx using hy_ex
  have hξ0_le : ∀ k : ℕ, |μ k * P k| ≤ 1 / 8 := fun k ↦ by
    rw [abs_mul, abs_of_pos (hP_pos k)]
    have hk : |μ k| ≤ (1 / 8 : ℝ) * (P k)⁻¹ := hμ k
    calc |μ k| * P k ≤ ((1 / 8 : ℝ) * (P k)⁻¹) * P k :=
          mul_le_mul_of_nonneg_right hk (hP_pos k).le
      _ = 1 / 8 := by rw [mul_assoc, inv_mul_cancel₀ (hP_pos k).ne', mul_one]
  obtain ⟨full, hfull_tail, _⟩ :=
    robertsonWeb_tight_tail_mem htight s y hy_mem (fun k ↦ μ k * P k) hξ0_le 0
  have hfull_sum : HasSum (fun k : ℕ ↦ μ k • x k) full := by
    refine hfull_tail.congr_fun fun k ↦ ?_
    rw [zero_add, ← hyx k, smul_smul]
  let out : ℕ → F := fun p ↦ full - ∑ j ∈ Finset.range p, μ j • x j
  have hout_sum : ∀ p : ℕ, HasSum (fun r : ℕ ↦ μ (p + r) • x (p + r)) (out p) := fun p ↦ by
    have heq : full = out p + ∑ i ∈ Finset.range p, μ i • x i := (sub_add_cancel full _).symm
    exact ((hasSum_nat_add_iff p).mpr (heq ▸ hfull_sum)).congr_fun fun r ↦ by rw [add_comm p r]
  refine ⟨out, hout_sum, fun p ↦ ?_⟩
  change out p ∈ ⋂ j : Fin (p + 1), _
  refine mem_iInter.mpr fun j ↦ ?_
  let q : ℕ := j.1
  let ξ : ℕ → ℝ := fun k ↦ if k < p then 0 else μ k * (P k / P q)
  have hξ_le : ∀ k : ℕ, |ξ k| ≤ 1 / 8 := fun k ↦ by
    by_cases hk : k < p
    · simp [ξ, hk]
    · simp only [ξ, hk, ↓reduceIte]
      have hPk_div_pos : 0 < P k / P q := div_pos (hP_pos k) (hP_pos q)
      rw [abs_mul, abs_of_pos hPk_div_pos]
      have hμk : |μ k| ≤ (1 / 8 : ℝ) * (P k)⁻¹ := hμ k
      have hinv_le : (P q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hP_ge_one q)
      calc |μ k| * (P k / P q)
          ≤ ((1 / 8 : ℝ) * (P k)⁻¹) * (P k / P q) :=
            mul_le_mul_of_nonneg_right hμk hPk_div_pos.le
        _ = (1 / 8 : ℝ) * (P q)⁻¹ := by
            field_simp [(hP_pos k).ne', (hP_pos q).ne']
        _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 1 / 8 := mul_one _
  obtain ⟨w, hw_sum, hw_mem⟩ := robertsonWeb_tight_tail_mem htight s y hy_mem ξ hξ_le p
  have hw_eq : (P q)⁻¹ • out p = w := by
    have h1 : HasSum (fun r : ℕ ↦ (P q)⁻¹ • (μ (p + r) • x (p + r))) ((P q)⁻¹ • out p) :=
      (hout_sum p).const_smul (P q)⁻¹
    refine h1.unique (hw_sum.congr_fun fun r ↦ ?_)
    have hge : ¬ (p + r < p) := by omega
    simp only [ξ, hge, ↓reduceIte]
    rw [← hyx (p + r), smul_smul, smul_smul]
    congr 1; ring
  have hqp : q ≤ p := Nat.lt_succ_iff.mp j.2
  have hsub : W.strand s p ⊆ W.strand s q := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqp
    have h1 := W.strand_add_subset_pow_half_smul s q d
    rw [← hd] at h1
    exact h1.trans (by
      rintro z ⟨u, hu, rfl⟩
      exact (W.absConvex q _).1.smul_mem (by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (by norm_num)) hu)
  have hmem_q : w ∈ W.strand s q := hsub hw_mem
  have heq_x : (∏ i : Fin (j.1 + 1),
      (((fun i : Fin (p + 1) ↦ s i) ⟨i.1, by omega⟩ : ℝ) + 1)) • w = out p := by
    have hPq : (∏ i : Fin (j.1 + 1),
        (((fun i : Fin (p + 1) ↦ s i) ⟨i.1, by omega⟩ : ℝ) + 1)) = P q := rfl
    rw [hPq, ← hw_eq, smul_smul, mul_inv_cancel₀ (hP_pos q).ne', one_smul]
  exact ⟨w, hmem_q, heq_x⟩

/-- **Valdivia's Equivalence (`[QLB, 4.1, p. 153]`)**, tight Robertson web form: a Hausdorff real
topological vector space with continuous scalar multiplication is a quasi-(LB) space if and only
if it admits an ordered tight Robertson web. -/
theorem isQuasiLB_iff_exists_tight_robertsonWeb [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] :
    IsQuasiLB F ↔ ∃ W : RobertsonWeb F, W.IsOrdered ∧ W.IsTight := by
  refine ⟨fun ⟨⟨Q⟩⟩ ↦ ⟨Q.toRobertsonWeb, Q.toRobertsonWeb_isOrdered, Q.toRobertsonWeb_isTight⟩, ?_⟩
  rintro ⟨W, hord, htight⟩
  exact isQuasiLB_iff_exists_strict_reseauWeb.mpr
    ⟨RobertsonWeb.toReseauWeb W hord, RobertsonWeb.toReseauWeb_isOrdered hord,
      RobertsonWeb.IsTight.toReseauWeb_isStrict hord htight⟩

end ConverseEquivalence

end PaperLib

end
