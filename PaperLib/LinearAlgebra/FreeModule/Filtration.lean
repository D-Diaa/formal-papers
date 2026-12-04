module

public import PaperLib.LinearAlgebra.Submodule.Saturation

import PaperLib.LinearAlgebra.Projective.DualBasis
import TauCeti.LinearAlgebra.ExtensionBasis
import TauCeti.LinearAlgebra.FreeModule.Filtration

/-!
# Well-Ordered Filtrations, Transfinite Basis Assembly, and Saturated Flag Bases

Extending `TauCeti.LinearAlgebra.FreeModule.Filtration` (`Module.Free.of_filtration`),
`TauCeti.LinearAlgebra.ExtensionBasis` (`TauCeti.extensionBasis`), and
`PaperLib.LinearAlgebra.Submodule.Saturation` (`Submodule.IsSaturated`), this module develops
transfinite filtration splittings over arbitrary associative unital rings and simultaneous adapted
flag bases for saturated submodules over principal ideal domains:

1. **Transfinite predecessor submodules and graded pieces**: `Submodule.filtrationPred F i = ⨆ j <
   i, F j`, `Submodule.filtrationGraded F i = F i ⧸ (filtrationPred F i).submoduleOf (F i)`, and
   `Submodule.filtrationGradedMkQ`.
2. **Transfinite filtration splitting, `Sigma`-basis assembly, and well-ordering sharpness**:
   injectivity over any linear order, direct-sum isomorphism `Submodule.filtrationDirectSumEquiv`
   with support characterizations, transfinite projectivity and freeness, `Sigma`-basis assembly
   `Submodule.filtrationSigmaBasis` with span recovery and cardinal rank additivity, `ℕ ×ₗ ℕ`
   specialization, and the `ℕᵒᵈ` obstruction on `ZMod 2`.
3. **Saturated submodules and simultaneous adapted flag bases over PIDs**: five-way `List.TFAE`
   (`Submodule.isSaturated_pid_tfae`), `iff` bridges, simultaneous adapted flag basis theorem
   (`Submodule.exists_adapted_basis_of_saturated_flag`), and `ℤ × ℤ` witnesses.

## Main declarations

* `Submodule.filtrationPred`, `Submodule.filtrationGraded`, `Submodule.filtrationGradedMkQ`:
  strictly preceding submodule, transfinite graded piece, and canonical quotient projection.
* `Submodule.filtrationDirectSumToModule`, `Submodule.filtrationDirectSumToModule_injective`,
  `Submodule.filtrationDirectSumEquiv`,
  `Submodule.mem_filtration_iff_filtrationDirectSumEquiv_symm`,
  `Submodule.mem_filtrationPred_iff_filtrationDirectSumEquiv_symm`: direct-sum assembly map,
  injectivity, well-ordered `R`-linear isomorphism, and stagewise support characterizations.
* `Module.Projective.of_wellFoundedLT_filtration`, `Module.Free.of_wellFoundedLT_filtration`,
  `Module.Free.of_prodLex_nat_filtration`: transfinite projectivity, freeness, and `ℕ ×ₗ ℕ`
  bi-filtrations.
* `Submodule.filtrationSigmaBasis`, `Submodule.filtration_eq_span_filtrationSigmaBasis`,
  `Submodule.filtrationPred_eq_span_filtrationSigmaBasis`,
  `Submodule.lift_rank_eq_sum_filtrationGraded`, `Submodule.rank_eq_sum_filtrationGraded`:
  global `Sigma`-basis assembly, stagewise span recovery, and cardinal rank additivity.
* `Submodule.natOrderDualZModTwoFiltration`, `Submodule.not_free_zmod_two_int`,
  `Submodule.natOrderDualZModTwoFiltration_obstruction`, `Submodule.prodLexFinsuppIntFiltration`:
  non-well-foundedness obstruction on `ℕᵒᵈ` and `ZMod 2`, plus a `ℕ ×ₗ ℕ` witness.
* `Submodule.isSaturated_pid_tfae`, `Submodule.isSaturated_iff_free_quotient`,
  `Submodule.isSaturated_iff_forall_basis_extend`,
  `Submodule.exists_adapted_basis_of_saturated_flag`: five-way PID saturation characterization,
  `iff` bridges, simultaneous adapted flag basis theorem, and `ℤ × ℤ` witnesses.
-/

@[expose] public section

open scoped DirectSum

namespace Submodule

/-! ### Transfinite predecessor submodules and associated graded pieces -/

section Predecessor

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Preorder ι]

/-- Strictly preceding submodule `F_{< i} = ⨆ j < i, F j` of an `ι`-indexed family `F`. -/
def filtrationPred (F : ι → Submodule R M) (i : ι) : Submodule R M := ⨆ j < i, F j

theorem filtrationPred_def (F : ι → Submodule R M) (i : ι) :
    filtrationPred F i = ⨆ j < i, F j := rfl

/-- Every earlier stage `F j` with `j < i` is contained in `Submodule.filtrationPred F i`. -/
theorem le_filtrationPred_of_lt {F : ι → Submodule R M} {j i : ι} (hji : j < i) :
    F j ≤ filtrationPred F i := le_iSup₂_of_le j hji le_rfl

/-- `Submodule.filtrationPred F` is monotone in the stage index `i`. -/
theorem filtrationPred_mono {F : ι → Submodule R M} {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    filtrationPred F i₁ ≤ filtrationPred F i₂ :=
  iSup₂_le fun _ hj ↦ le_filtrationPred_of_lt (lt_of_lt_of_le hj h)

/-- When `F` is monotone, `Submodule.filtrationPred F i` is contained in `F i`. -/
theorem filtrationPred_le {F : ι → Submodule R M} (hF : Monotone F) (i : ι) :
    filtrationPred F i ≤ F i := iSup₂_le fun _ hj ↦ hF hj.le

end Predecessor

section OrderBot

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Preorder ι] [OrderBot ι]

/-- At `⊥` in an index set with `OrderBot`, `Submodule.filtrationPred F ⊥ = ⊥`. -/
@[simp, grind =]
theorem filtrationPred_bot (F : ι → Submodule R M) : filtrationPred F ⊥ = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun _ hj ↦ absurd hj not_lt_bot)

end OrderBot

section NatPredecessor

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- For an `ℕ`-indexed submodule family `F`, `Submodule.filtrationPred F 0 = ⊥`. -/
@[simp, grind =]
theorem filtrationPred_nat_zero (F : ℕ → Submodule R M) : filtrationPred F 0 = ⊥ :=
  filtrationPred_bot F

/-- For a monotone `ℕ`-indexed family `F`, `Submodule.filtrationPred F (n + 1) = F n`. -/
theorem filtrationPred_nat_succ {F : ℕ → Submodule R M} (hF : Monotone F) (n : ℕ) :
    filtrationPred F (n + 1) = F n :=
  le_antisymm (iSup₂_le fun _ hj ↦ hF (Nat.lt_succ_iff.mp hj))
    (le_filtrationPred_of_lt (Nat.lt_succ_self n))

end NatPredecessor

section Graded

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Preorder ι]

/-- The `i`-th transfinite graded piece `gr_i(F) = F_i / (F_{< i} ⊓ F_i)` of `F : ι → Submodule R M`
formed without requiring monotonicity via `Submodule.submoduleOf`. -/
abbrev filtrationGraded (F : ι → Submodule R M) (i : ι) : Type _ :=
  F i ⧸ (filtrationPred F i).submoduleOf (F i)

/-- The canonical surjective `R`-linear projection `π_i : F i →ₗ[R] filtrationGraded F i`. -/
def filtrationGradedMkQ (F : ι → Submodule R M) (i : ι) : F i →ₗ[R] filtrationGraded F i :=
  ((filtrationPred F i).submoduleOf (F i)).mkQ

theorem filtrationGradedMkQ_def (F : ι → Submodule R M) (i : ι) :
    filtrationGradedMkQ F i = ((filtrationPred F i).submoduleOf (F i)).mkQ := rfl

@[simp, grind =]
theorem filtrationGradedMkQ_apply (F : ι → Submodule R M) (i : ι) (x : F i) :
    filtrationGradedMkQ F i x = Submodule.Quotient.mk x := rfl

@[simp]
theorem ker_filtrationGradedMkQ (F : ι → Submodule R M) (i : ι) :
    LinearMap.ker (filtrationGradedMkQ F i) = (filtrationPred F i).submoduleOf (F i) :=
  Submodule.ker_mkQ _

@[simp]
theorem range_filtrationGradedMkQ (F : ι → Submodule R M) (i : ι) :
    LinearMap.range (filtrationGradedMkQ F i) = ⊤ := Submodule.range_mkQ _

/-- The quotient projection `Submodule.filtrationGradedMkQ F i` is surjective. -/
theorem filtrationGradedMkQ_surjective (F : ι → Submodule R M) (i : ι) :
    Function.Surjective (filtrationGradedMkQ F i) := Submodule.mkQ_surjective _

/-- `filtrationGradedMkQ F i x = 0` if and only if `(x : M) ∈ filtrationPred F i`. -/
theorem filtrationGradedMkQ_eq_zero_iff {F : ι → Submodule R M} {i : ι} {x : F i} :
    filtrationGradedMkQ F i x = 0 ↔ (x : M) ∈ filtrationPred F i := by
  rw [← LinearMap.mem_ker, ker_filtrationGradedMkQ, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.coe_subtype]

end Graded

/-! ### Transfinite filtration splitting over linear and well-founded orders -/

section LinearOrderSplitting

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder ι]

/-- Direct-sum assembly map `(⨁ i, filtrationGraded F i) →ₗ[R] M` summing `(σ i (q i) : M)`. -/
def filtrationDirectSumToModule (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i) : (⨁ i, filtrationGraded F i) →ₗ[R] M :=
  DirectSum.toModule R ι M fun i ↦ (F i).subtype ∘ₗ σ i

theorem filtrationDirectSumToModule_def (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i) :
    filtrationDirectSumToModule F σ = DirectSum.toModule R ι M fun i ↦ (F i).subtype ∘ₗ σ i := rfl

@[simp, grind =]
theorem filtrationDirectSumToModule_lof (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i) (i : ι) (q : filtrationGraded F i) :
    filtrationDirectSumToModule F σ (DirectSum.lof R ι (filtrationGraded F) i q) = (σ i q : M) := by
  rw [filtrationDirectSumToModule_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    Submodule.coe_subtype]

/-- If `F` is monotone and `d.support ⊆ {i | i ≤ j}`, then `filtrationDirectSumToModule F σ d`
belongs to `F j`. -/
theorem filtrationDirectSumToModule_mem_of_support_le {F : ι → Submodule R M} (hF : Monotone F)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i) [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)]
    {j : ι} {d : ⨁ i, filtrationGraded F i} (hd : ∀ i ∈ d.support, i ≤ j) :
    filtrationDirectSumToModule F σ d ∈ F j := by
  have hsum : d = ∑ i ∈ d.support, DirectSum.lof R ι (filtrationGraded F) i (d i) :=
    (DFinsupp.sum_single (f := d)).symm
  rw [hsum, map_sum]
  exact Submodule.sum_mem (F j) fun i hi ↦ by
    rw [filtrationDirectSumToModule_lof]
    exact hF (hd i hi) (σ i (d i)).2

/-- If `d.support ⊆ {i | i < j}`, then `filtrationDirectSumToModule F σ d` belongs to
`filtrationPred F j`. -/
theorem filtrationDirectSumToModule_mem_filtrationPred_of_support_lt (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i) [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)]
    {j : ι} {d : ⨁ i, filtrationGraded F i} (hd : ∀ i ∈ d.support, i < j) :
    filtrationDirectSumToModule F σ d ∈ filtrationPred F j := by
  have hsum : d = ∑ i ∈ d.support, DirectSum.lof R ι (filtrationGraded F) i (d i) :=
    (DFinsupp.sum_single (f := d)).symm
  rw [hsum, map_sum]
  exact Submodule.sum_mem (filtrationPred F j) fun i hi ↦ by
    rw [filtrationDirectSumToModule_lof]
    exact le_filtrationPred_of_lt (hd i hi) (σ i (d i)).2

private lemma notMem_filtrationPred_of_mem_support_of_le {F : ι → Submodule R M}
    {σ : ∀ i, filtrationGraded F i →ₗ[R] F i}
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] {d : ⨁ i, filtrationGraded F i} {m : ι}
    (hm : m ∈ d.support) (hmax : ∀ i ∈ d.support, i ≤ m)
    (hdm : filtrationDirectSumToModule F σ d ∈ filtrationPred F m) : False := by
  have hsplit : filtrationDirectSumToModule F σ d =
      filtrationDirectSumToModule F σ (d.erase m) + (σ m (d m) : M) := by
    conv_lhs => rw [← DFinsupp.erase_add_single m d]
    rw [map_add]
    exact congrArg _ (filtrationDirectSumToModule_lof F σ m (d m))
  have herase : filtrationDirectSumToModule F σ (d.erase m) ∈ filtrationPred F m :=
    filtrationDirectSumToModule_mem_filtrationPred_of_support_lt F σ fun i hi ↦ by
      rw [DFinsupp.support_erase, Finset.mem_erase] at hi
      exact lt_of_le_of_ne (hmax i hi.2) hi.1
  have hσm : (σ m (d m) : M) ∈ filtrationPred F m := by
    have hsub := (filtrationPred F m).sub_mem hdm herase
    rwa [hsplit, add_sub_cancel_left] at hsub
  have hid : filtrationGradedMkQ F m (σ m (d m)) = d m := LinearMap.congr_fun (hσ m) (d m)
  exact (DFinsupp.mem_support_iff.mp hm) (hid ▸ filtrationGradedMkQ_eq_zero_iff.mpr hσm)

/-- Over any linearly ordered index set `ι` (without well-foundedness), if each `σ i` is a right
inverse to `filtrationGradedMkQ F i`, then `filtrationDirectSumToModule F σ` is injective. -/
theorem filtrationDirectSumToModule_injective {F : ι → Submodule R M}
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) :
    Function.Injective (filtrationDirectSumToModule F σ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro d hd
  by_contra hne
  have hsupp : d.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (DFinsupp.support_eq_empty.not.mpr hne)
  let m := d.support.max' hsupp
  exact (notMem_filtrationPred_of_mem_support_of_le hσ (Finset.max'_mem d.support hsupp)
    (fun i hi ↦ Finset.le_max' d.support i hi) (hd.symm ▸ (filtrationPred F m).zero_mem)).elim

/-- Support characterization of `F j`: for monotone `F` and sections `σ` of `filtrationGradedMkQ F`,
`filtrationDirectSumToModule F σ d ∈ F j` iff `∀ i ∈ d.support, i ≤ j`. -/
theorem filtrationDirectSumToModule_mem_iff {F : ι → Submodule R M} (hF : Monotone F)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (d : ⨁ i, filtrationGraded F i) :
    filtrationDirectSumToModule F σ d ∈ F j ↔ ∀ i ∈ d.support, i ≤ j := by
  refine ⟨fun hmem i₀ hi₀ ↦ ?_, filtrationDirectSumToModule_mem_of_support_le hF σ⟩
  by_contra! hji
  let m := d.support.max' ⟨i₀, hi₀⟩
  exact notMem_filtrationPred_of_mem_support_of_le hσ (Finset.max'_mem d.support ⟨i₀, hi₀⟩)
    (fun i hi ↦ Finset.le_max' d.support i hi)
    (le_filtrationPred_of_lt (lt_of_lt_of_le hji (Finset.le_max' d.support i₀ hi₀)) hmem)

/-- Support characterization of `filtrationPred F j`: for sections `σ` of `filtrationGradedMkQ F`,
`filtrationDirectSumToModule F σ d ∈ filtrationPred F j` iff `∀ i ∈ d.support, i < j`. -/
theorem filtrationDirectSumToModule_mem_filtrationPred_iff (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (d : ⨁ i, filtrationGraded F i) :
    filtrationDirectSumToModule F σ d ∈ filtrationPred F j ↔ ∀ i ∈ d.support, i < j := by
  refine ⟨fun hmem i₀ hi₀ ↦ ?_, filtrationDirectSumToModule_mem_filtrationPred_of_support_lt F σ⟩
  by_contra! hji
  let m := d.support.max' ⟨i₀, hi₀⟩
  exact notMem_filtrationPred_of_mem_support_of_le hσ (Finset.max'_mem d.support ⟨i₀, hi₀⟩)
    (fun i hi ↦ Finset.le_max' d.support i hi)
    (filtrationPred_mono (hji.trans (Finset.le_max' d.support i₀ hi₀)) hmem)

end LinearOrderSplitting

section WellFoundedSplitting

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder ι] [WellFoundedLT ι]

/-- Transfinite stagewise surjectivity: over a well-ordered set `ι`, every stage `F i` lies in
`LinearMap.range (filtrationDirectSumToModule F σ)` when `σ` splits `filtrationGradedMkQ F`. -/
theorem le_range_filtrationDirectSumToModule (F : ι → Submodule R M)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) (i : ι) :
    F i ≤ LinearMap.range (filtrationDirectSumToModule F σ) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hpred : filtrationPred F i ≤ LinearMap.range (filtrationDirectSumToModule F σ) :=
      iSup₂_le fun j hj ↦ ih j hj
    intro x hx
    let q : filtrationGraded F i := filtrationGradedMkQ F i ⟨x, hx⟩
    have hsub_zero : filtrationGradedMkQ F i (⟨x, hx⟩ - σ i q) = 0 := by
      rw [map_sub, show filtrationGradedMkQ F i (σ i q) = q from LinearMap.congr_fun (hσ i) q,
        sub_self]
    have hsum := (LinearMap.range (filtrationDirectSumToModule F σ)).add_mem
      (hpred (filtrationGradedMkQ_eq_zero_iff.mp hsub_zero))
      ⟨DirectSum.lof R ι (filtrationGraded F) i q, filtrationDirectSumToModule_lof F σ i q⟩
    rwa [Submodule.coe_sub, sub_add_cancel] at hsum

/-- Over a well-ordered set `ι`, if `⨆ i, F i = ⊤` and `σ` splits `filtrationGradedMkQ F`, then
`filtrationDirectSumToModule F σ` is surjective. -/
theorem filtrationDirectSumToModule_surjective {F : ι → Submodule R M} (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) :
    Function.Surjective (filtrationDirectSumToModule F σ) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
  exact iSup_le (le_range_filtrationDirectSumToModule F σ hσ)

/-- Over a well-ordered set `ι`, if `⨆ i, F i = ⊤` and `σ` splits `filtrationGradedMkQ F`, then
`filtrationDirectSumToModule F σ` is bijective. -/
theorem filtrationDirectSumToModule_bijective {F : ι → Submodule R M} (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) :
    Function.Bijective (filtrationDirectSumToModule F σ) :=
  ⟨filtrationDirectSumToModule_injective σ hσ, filtrationDirectSumToModule_surjective htop σ hσ⟩

/-- The `R`-linear isomorphism `(⨁ i, filtrationGraded F i) ≃ₗ[R] M` induced by sections `σ` of
`filtrationGradedMkQ F` along an exhaustive filtration over a well-ordered set `ι`. -/
noncomputable def filtrationDirectSumEquiv (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) :
    (⨁ i, filtrationGraded F i) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (filtrationDirectSumToModule F σ)
    (filtrationDirectSumToModule_bijective htop σ hσ)

theorem filtrationDirectSumEquiv_def (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) :
    filtrationDirectSumEquiv F htop σ hσ = LinearEquiv.ofBijective (filtrationDirectSumToModule F σ)
      (filtrationDirectSumToModule_bijective htop σ hσ) := rfl

@[simp, grind =]
theorem filtrationDirectSumEquiv_apply (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    (d : ⨁ i, filtrationGraded F i) :
    filtrationDirectSumEquiv F htop σ hσ d = filtrationDirectSumToModule F σ d := rfl

/-- Evaluating `Submodule.filtrationDirectSumEquiv` on `DirectSum.lof` recovers `(σ i q : M)`. -/
theorem filtrationDirectSumEquiv_lof (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id) (i : ι) (q : filtrationGraded F i) :
    filtrationDirectSumEquiv F htop σ hσ (DirectSum.lof R ι (filtrationGraded F) i q) =
      (σ i q : M) := filtrationDirectSumToModule_lof F σ i q

/-- Under `Submodule.filtrationDirectSumEquiv` for monotone exhaustive `F`, `x ∈ F j` iff every
`i` in `((filtrationDirectSumEquiv ...).symm x).support` satisfies `i ≤ j`. -/
theorem mem_filtration_iff_filtrationDirectSumEquiv_symm {F : ι → Submodule R M}
    (hF : Monotone F) (htop : ⨆ i, F i = ⊤) (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (x : M) :
    x ∈ F j ↔ ∀ i ∈ ((filtrationDirectSumEquiv F htop σ hσ).symm x).support, i ≤ j := by
  let e := filtrationDirectSumEquiv F htop σ hσ
  conv_lhs => rw [← e.apply_symm_apply x]
  exact filtrationDirectSumToModule_mem_iff hF σ hσ j (e.symm x)

/-- Under `Submodule.filtrationDirectSumEquiv`, `x ∈ filtrationPred F j` iff every `i` in
`((filtrationDirectSumEquiv ...).symm x).support` satisfies `i < j`. -/
theorem mem_filtrationPred_iff_filtrationDirectSumEquiv_symm (F : ι → Submodule R M)
    (htop : ⨆ i, F i = ⊤) (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (x : M) :
    x ∈ filtrationPred F j ↔
      ∀ i ∈ ((filtrationDirectSumEquiv F htop σ hσ).symm x).support, i < j := by
  let e := filtrationDirectSumEquiv F htop σ hσ
  conv_lhs => rw [← e.apply_symm_apply x]
  exact filtrationDirectSumToModule_mem_filtrationPred_iff F σ hσ j (e.symm x)

/-- Stagewise image identification for `F j` under `Submodule.filtrationDirectSumEquiv`. -/
theorem mem_filtration_iff_exists_support_le {F : ι → Submodule R M} (hF : Monotone F)
    (htop : ⨆ i, F i = ⊤) (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (x : M) :
    x ∈ F j ↔ ∃ d : ⨁ i, filtrationGraded F i,
      (∀ i ∈ d.support, i ≤ j) ∧ filtrationDirectSumEquiv F htop σ hσ d = x :=
  let e := filtrationDirectSumEquiv F htop σ hσ
  ⟨fun hx ↦ ⟨e.symm x, (mem_filtration_iff_filtrationDirectSumEquiv_symm hF htop σ hσ j x).mp hx,
    e.apply_symm_apply x⟩, fun ⟨_, hd, hdx⟩ ↦
    hdx ▸ filtrationDirectSumToModule_mem_of_support_le hF σ hd⟩

/-- Stagewise image identification for `filtrationPred F j` under
`Submodule.filtrationDirectSumEquiv`. -/
theorem mem_filtrationPred_iff_exists_support_lt (F : ι → Submodule R M)
    (htop : ⨆ i, F i = ⊤) (σ : ∀ i, filtrationGraded F i →ₗ[R] F i)
    (hσ : ∀ i, filtrationGradedMkQ F i ∘ₗ σ i = LinearMap.id)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (j : ι) (x : M) :
    x ∈ filtrationPred F j ↔ ∃ d : ⨁ i, filtrationGraded F i,
      (∀ i ∈ d.support, i < j) ∧ filtrationDirectSumEquiv F htop σ hσ d = x :=
  let e := filtrationDirectSumEquiv F htop σ hσ
  ⟨fun hx ↦ ⟨e.symm x, (mem_filtrationPred_iff_filtrationDirectSumEquiv_symm F htop σ hσ j x).mp hx,
    e.apply_symm_apply x⟩, fun ⟨_, hd, hdx⟩ ↦
    hdx ▸ filtrationDirectSumToModule_mem_filtrationPred_of_support_lt F σ hd⟩

/-- When `F` is exhaustive over a well-ordered set `ι` and every `filtrationGraded F i` is
projective over `R`, `(⨁ i, filtrationGraded F i)` is `R`-linearly isomorphic to `M`. -/
theorem nonempty_filtrationDirectSum_linearEquiv_of_projective
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (hproj : ∀ i, Module.Projective R (filtrationGraded F i)) :
    Nonempty ((⨁ i, filtrationGraded F i) ≃ₗ[R] M) := by
  have hsec : ∀ i, ∃ s : filtrationGraded F i →ₗ[R] F i,
      filtrationGradedMkQ F i ∘ₗ s = LinearMap.id := fun i ↦ by
    have : Module.Projective R (filtrationGraded F i) := hproj i
    exact Module.projective_lifting_property (filtrationGradedMkQ F i) LinearMap.id
      (filtrationGradedMkQ_surjective F i)
  choose σ hσ using hsec
  exact ⟨filtrationDirectSumEquiv F htop σ hσ⟩

end WellFoundedSplitting

end Submodule

/-! ### Transfinite projectivity, freeness, and global `Sigma`-basis assembly -/

namespace Module.Projective

/-- If `M` admits an exhaustive filtration `F : ι → Submodule R M` over a well-ordered set `ι`
with projective transfinite graded pieces, then `M` is projective over `R`. -/
theorem of_wellFoundedLT_filtration {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] [WellFoundedLT ι] (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (hproj : ∀ i, Module.Projective R (Submodule.filtrationGraded F i)) :
    Module.Projective R M := by
  obtain ⟨e⟩ := Submodule.nonempty_filtrationDirectSum_linearEquiv_of_projective F htop hproj
  have : ∀ i, Module.Projective R (Submodule.filtrationGraded F i) := hproj
  exact Module.Projective.of_equiv e

end Module.Projective

namespace Module.Free

/-- Transfinite generalization of `Module.Free.of_filtration`: if `M` admits an exhaustive
filtration `F : ι → Submodule R M` over a well-ordered set `ι` whose transfinite graded pieces
`Submodule.filtrationGraded F i` are all free over `R`, then `M` is free over `R`. -/
theorem of_wellFoundedLT_filtration {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] [WellFoundedLT ι] (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (hfree : ∀ i, Module.Free R (Submodule.filtrationGraded F i)) :
    Module.Free R M := by
  have hproj : ∀ i, Module.Projective R (Submodule.filtrationGraded F i) := fun i ↦ by
    have : Module.Free R (Submodule.filtrationGraded F i) := hfree i
    infer_instance
  obtain ⟨e⟩ := Submodule.nonempty_filtrationDirectSum_linearEquiv_of_projective F htop hproj
  have : ∀ i, Module.Free R (Submodule.filtrationGraded F i) := hfree
  exact Module.Free.of_equiv e

/-- Specialization of `Module.Free.of_wellFoundedLT_filtration` to lexicographic bi-filtrations
indexed by `ℕ ×ₗ ℕ`. -/
theorem of_prodLex_nat_filtration {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (F : ℕ ×ₗ ℕ → Submodule R M) (htop : ⨆ p, F p = ⊤)
    (hfree : ∀ p, Module.Free R (Submodule.filtrationGraded F p)) :
    Module.Free R M := of_wellFoundedLT_filtration F htop hfree

end Module.Free

namespace Submodule

section SigmaBasisAndRank

universe uR uM uι

private lemma dfinsupp_basis_apply_lof {ι R : Type*} [DecidableEq ι] [Semiring R]
    {Q : ι → Type*} [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)]
    {κ : ι → Type*} (b : ∀ i, Module.Basis (κ i) R (Q i)) (p : Σ i, κ i) :
    (DFinsupp.basis b p : ⨁ i, Q i) = DirectSum.lof R ι Q p.1 (b p.1 p.2) := by
  change (DFinsupp.basis b p : Π₀ i, Q i) = DFinsupp.single p.1 (b p.1 p.2)
  simp [DFinsupp.basis, Module.Basis.coe_ofRepr, DFinsupp.mapRange.linearEquiv_apply]

/-- Given `R`-bases `b i` of `filtrationGraded F i` and lifts `v i k ∈ F i`, universal basis
extension constructs a canonical `R`-linear map `filtrationGraded F i →ₗ[R] F i`. -/
noncomputable def filtrationBasisSection {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Preorder ι] {κ : ι → Type*} (F : ι → Submodule R M)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i) (i : ι) :
    filtrationGraded F i →ₗ[R] F i := (b i).constr ℕ fun k ↦ ⟨v i k, hv_mem i k⟩

theorem filtrationBasisSection_def {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Preorder ι] {κ : ι → Type*} (F : ι → Submodule R M)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i) (i : ι) :
    filtrationBasisSection F b v hv_mem i = (b i).constr ℕ fun k ↦ ⟨v i k, hv_mem i k⟩ := rfl

@[simp, grind =]
theorem filtrationBasisSection_basis {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Preorder ι] {κ : ι → Type*} (F : ι → Submodule R M)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i) (i : ι) (k : κ i) :
    filtrationBasisSection F b v hv_mem i (b i k) = ⟨v i k, hv_mem i k⟩ :=
  (b i).constr_basis ℕ (fun m ↦ (⟨v i m, hv_mem i m⟩ : F i)) k

/-- Each `Submodule.filtrationBasisSection` is a right inverse to `filtrationGradedMkQ F i`. -/
theorem filtrationGradedMkQ_comp_filtrationBasisSection {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Preorder ι] {κ : ι → Type*} (F : ι → Submodule R M)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) (i : ι) :
    filtrationGradedMkQ F i ∘ₗ filtrationBasisSection F b v hv_mem i = LinearMap.id :=
  (b i).ext fun k ↦ by
    rw [LinearMap.comp_apply, filtrationBasisSection_basis, hv_mk, LinearMap.id_apply]

/-- Explicit global `Sigma`-indexed basis assembly: along an exhaustive filtration `F` indexed by a
well-ordered set `ι`, lifting an `R`-basis `b i` of each graded piece `filtrationGraded F i` to
elements `v i k ∈ F i` assembles into an `R`-basis of `M` indexed by `Σ i : ι, κ i`. -/
noncomputable def filtrationSigmaBasis {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) :
    Module.Basis (Σ i : ι, κ i) R M :=
  (DFinsupp.basis b).map
    (filtrationDirectSumEquiv F htop (filtrationBasisSection F b v hv_mem)
      (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk))

theorem filtrationSigmaBasis_def {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) :
    filtrationSigmaBasis F htop b v hv_mem hv_mk = (DFinsupp.basis b).map
      (filtrationDirectSumEquiv F htop (filtrationBasisSection F b v hv_mem)
        (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk)) := rfl

@[simp, grind =]
theorem filtrationSigmaBasis_apply {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) (p : Σ i : ι, κ i) :
    filtrationSigmaBasis F htop b v hv_mem hv_mk p = v p.1 p.2 := by
  rw [filtrationSigmaBasis_def, Module.Basis.map_apply, dfinsupp_basis_apply_lof,
    filtrationDirectSumEquiv_lof, filtrationBasisSection_basis]

private lemma eq_span_filtrationSigmaBasis_of_mem_iff {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k)
    [∀ i (q : filtrationGraded F i), Decidable (q ≠ 0)] (P : Submodule R M) (S : Set ι)
    (hmem : ∀ x : M, x ∈ P ↔ ∀ i ∈ ((filtrationDirectSumEquiv F htop
      (filtrationBasisSection F b v hv_mem)
      (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk)).symm x).support,
      i ∈ S) :
    P = Submodule.span R {v p.1 p.2 | (p : Σ i : ι, κ i) (_ : p.1 ∈ S)} := by
  classical
  let e := filtrationDirectSumEquiv F htop (filtrationBasisSection F b v hv_mem)
    (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk)
  let bM := filtrationSigmaBasis F htop b v hv_mem hv_mk
  have hset : {v p.1 p.2 | (p : Σ i : ι, κ i) (_ : p.1 ∈ S)} =
      bM '' {p : Σ i : ι, κ i | p.1 ∈ S} := by
    ext x
    have hbM_eq : ∀ p, bM p = v p.1 p.2 := filtrationSigmaBasis_apply F htop b v hv_mem hv_mk
    exact ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨p, hp, (hbM_eq p).trans hxp⟩,
      fun ⟨p, hp, hxp⟩ ↦ ⟨p, hp, (hbM_eq p).symm.trans hxp⟩⟩
  have hrep : ∀ (x : M) (p : Σ i, κ i), bM.repr x p = (b p.1).repr ((e.symm x) p.1) p.2 := by
    intro x p
    rw [show bM = (DFinsupp.basis b).map e from rfl, Module.Basis.map_repr,
      LinearEquiv.trans_apply]
    rfl
  rw [hset]
  ext x
  rw [bM.mem_span_image, hmem x]
  refine ⟨fun hx p hp ↦ ?_, fun hx i hi ↦ ?_⟩
  · have hne : bM.repr x p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hp)
    exact hx p.1 (DFinsupp.mem_support_iff.mpr fun h0 ↦
      hne (by rw [hrep x p, h0, map_zero, Finsupp.zero_apply]))
  · have hxi : (e.symm x) i ≠ 0 := DFinsupp.mem_support_iff.mp hi
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hxi ((b i).repr.injective (h0.trans (map_zero _).symm))
    have hbm : (⟨i, k⟩ : Σ i, κ i) ∈ (bM.repr x).support := by
      rw [Finsupp.mem_support_iff, hrep x ⟨i, k⟩]
      exact Finsupp.mem_support_iff.mp hk
    exact hx (Finset.mem_coe.mpr hbm)

/-- Stagewise span recovery for `F j`: for a monotone exhaustive filtration `F` indexed by a
well-ordered set `ι`, `F j` is spanned by `{v i k | i ≤ j}`. -/
theorem filtration_eq_span_filtrationSigmaBasis {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    {F : ι → Submodule R M} (hF : Monotone F) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) (j : ι) :
    F j = Submodule.span R {v p.1 p.2 | (p : Σ i : ι, κ i) (_ : p.1 ≤ j)} := by
  classical
  exact eq_span_filtrationSigmaBasis_of_mem_iff F htop b v hv_mem hv_mk (F j) {i | i ≤ j}
    (mem_filtration_iff_filtrationDirectSumEquiv_symm hF htop
      (filtrationBasisSection F b v hv_mem)
      (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk) j)

/-- Predecessor span recovery for `filtrationPred F j`: along an exhaustive filtration `F` indexed
by a well-ordered set `ι`, `filtrationPred F j` is spanned by `{v i k | i < j}`. -/
theorem filtrationPred_eq_span_filtrationSigmaBasis {R M ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [LinearOrder ι] [WellFoundedLT ι] {κ : ι → Type*}
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (b : ∀ i, Module.Basis (κ i) R (filtrationGraded F i))
    (v : (i : ι) → κ i → M) (hv_mem : ∀ i k, v i k ∈ F i)
    (hv_mk : ∀ i k, filtrationGradedMkQ F i ⟨v i k, hv_mem i k⟩ = b i k) (j : ι) :
    filtrationPred F j = Submodule.span R {v p.1 p.2 | (p : Σ i : ι, κ i) (_ : p.1 < j)} := by
  classical
  exact eq_span_filtrationSigmaBasis_of_mem_iff F htop b v hv_mem hv_mk
    (filtrationPred F j) {i | i < j}
    (mem_filtrationPred_iff_filtrationDirectSumEquiv_symm F htop
      (filtrationBasisSection F b v hv_mem)
      (filtrationGradedMkQ_comp_filtrationBasisSection F b v hv_mem hv_mk) j)

/-- Universe-polymorphic cardinal rank additivity across a well-ordered exhaustive filtration with
free graded pieces under `[StrongRankCondition R]`. -/
theorem lift_rank_eq_sum_filtrationGraded {R : Type uR} [Ring R] [StrongRankCondition R]
    {M : Type uM} [AddCommGroup M] [Module R M] {ι : Type uι} [LinearOrder ι] [WellFoundedLT ι]
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (hfree : ∀ i, Module.Free R (filtrationGraded F i)) :
    Cardinal.lift.{uι} (Module.rank R M) =
      Cardinal.sum fun i ↦ Module.rank R (filtrationGraded F i) := by
  have hproj : ∀ i, Module.Projective R (filtrationGraded F i) := fun i ↦ by
    have : Module.Free R (filtrationGraded F i) := hfree i
    infer_instance
  obtain ⟨e⟩ := nonempty_filtrationDirectSum_linearEquiv_of_projective F htop hproj
  have : ∀ i, Module.Free R (filtrationGraded F i) := hfree
  have h := e.symm.lift_rank_eq
  rwa [Cardinal.lift_umax.{uM, uι}, rank_directSum R (filtrationGraded F),
    Cardinal.lift_id'.{uM, max uM uι}] at h

/-- Same-universe cardinal rank additivity across a well-ordered exhaustive filtration with free
graded pieces under `[StrongRankCondition R]`:
`Module.rank R M = Cardinal.sum fun i ↦ Module.rank R (filtrationGraded F i)`. -/
theorem rank_eq_sum_filtrationGraded {R : Type uR} [Ring R] [StrongRankCondition R]
    {M : Type uM} [AddCommGroup M] [Module R M] {ι : Type uM} [LinearOrder ι] [WellFoundedLT ι]
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤)
    (hfree : ∀ i, Module.Free R (filtrationGraded F i)) :
    Module.rank R M = Cardinal.sum fun i ↦ Module.rank R (filtrationGraded F i) := by
  simpa only [Cardinal.lift_id] using lift_rank_eq_sum_filtrationGraded.{uR, uM, uM} F htop hfree

end SigmaBasisAndRank

/-! ### Non-well-foundedness counterexample on `ℕᵒᵈ` and `ℕ ×ₗ ℕ` positive witness -/

section TransfiniteWitnesses

/-- Constant filtration `F n = ⊤` on `M = ZMod 2` over `ℤ` indexed by `ℕᵒᵈ`. -/
def natOrderDualZModTwoFiltration : ℕᵒᵈ → Submodule ℤ (ZMod 2) := fun _ ↦ ⊤

@[simp, grind =]
theorem natOrderDualZModTwoFiltration_apply (i : ℕᵒᵈ) :
    natOrderDualZModTwoFiltration i = ⊤ := rfl

/-- `Submodule.natOrderDualZModTwoFiltration` is monotone on `ℕᵒᵈ`. -/
theorem monotone_natOrderDualZModTwoFiltration : Monotone natOrderDualZModTwoFiltration :=
  monotone_const

/-- `Submodule.natOrderDualZModTwoFiltration` is exhaustive (`⨆ i, F i = ⊤`). -/
theorem iSup_natOrderDualZModTwoFiltration : ⨆ i, natOrderDualZModTwoFiltration i = ⊤ :=
  ciSup_const

/-- Because every `i : ℕᵒᵈ` has strict predecessor `toDual (ofDual i + 1) < i`, every strictly
preceding submodule `filtrationPred natOrderDualZModTwoFiltration i` equals `⊤`. -/
@[simp, grind =]
theorem filtrationPred_natOrderDualZModTwoFiltration (i : ℕᵒᵈ) :
    filtrationPred natOrderDualZModTwoFiltration i = ⊤ :=
  let j : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual i + 1)
  top_unique ((natOrderDualZModTwoFiltration_apply j).symm.trans_le
    (le_filtrationPred_of_lt (Nat.lt_succ_self (OrderDual.ofDual i))))

/-- Every transfinite graded piece of `Submodule.natOrderDualZModTwoFiltration` is a subsingleton
(`gr_i(F) = 0`) and is therefore free over `ℤ`. -/
theorem free_filtrationGraded_natOrderDualZModTwoFiltration (i : ℕᵒᵈ) :
    Module.Free ℤ (filtrationGraded natOrderDualZModTwoFiltration i) := by
  have htop : (filtrationPred natOrderDualZModTwoFiltration i).submoduleOf
      (natOrderDualZModTwoFiltration i) = ⊤ := by
    rw [Submodule.submoduleOf_eq_top, filtrationPred_natOrderDualZModTwoFiltration]
    exact le_top
  have : Subsingleton (filtrationGraded natOrderDualZModTwoFiltration i) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact Module.Free.of_subsingleton ℤ (filtrationGraded natOrderDualZModTwoFiltration i)

/-- `ZMod 2` is not free as a `ℤ`-module, demonstrating that `[WellFoundedLT ι]` cannot be
omitted in `Module.Free.of_wellFoundedLT_filtration`. -/
theorem not_free_zmod_two_int : ¬ Module.Free ℤ (ZMod 2) := fun hF ↦ by
  have : Module.Free ℤ (ZMod 2) := hF
  exact Module.ProjectiveDualBasis.not_projective_int_zmod_two inferInstance

/-- **Well-ordering sharpness obstruction on `ℕᵒᵈ`**: the constant family
`Submodule.natOrderDualZModTwoFiltration` on `ZMod 2` over `ℤ` is monotone and exhaustive with
every strictly preceding submodule equal to `⊤` and every transfinite graded piece free over `ℤ`,
yet `ZMod 2` is neither projective nor free over `ℤ`. -/
theorem natOrderDualZModTwoFiltration_obstruction :
    Monotone natOrderDualZModTwoFiltration ∧
      ⨆ i, natOrderDualZModTwoFiltration i = ⊤ ∧
      (∀ i, filtrationPred natOrderDualZModTwoFiltration i = ⊤) ∧
      (∀ i, Module.Free ℤ (filtrationGraded natOrderDualZModTwoFiltration i)) ∧
      ¬ Module.Projective ℤ (ZMod 2) ∧ ¬ Module.Free ℤ (ZMod 2) :=
  ⟨monotone_natOrderDualZModTwoFiltration, iSup_natOrderDualZModTwoFiltration,
    filtrationPred_natOrderDualZModTwoFiltration,
    free_filtrationGraded_natOrderDualZModTwoFiltration,
    Module.ProjectiveDualBasis.not_projective_int_zmod_two, not_free_zmod_two_int⟩

/-- Positive `(ℕ ×ₗ ℕ)`-filtration on `(ℕ × ℕ) →₀ ℤ`: stage `p` consists of finitely supported
integer functions on `ℕ × ℕ` supported on `{q | toLex q ≤ p}`. -/
def prodLexFinsuppIntFiltration (p : ℕ ×ₗ ℕ) : Submodule ℤ ((ℕ × ℕ) →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {q : ℕ × ℕ | toLex q ≤ p}

theorem prodLexFinsuppIntFiltration_def (p : ℕ ×ₗ ℕ) :
    prodLexFinsuppIntFiltration p = Finsupp.supported ℤ ℤ {q : ℕ × ℕ | toLex q ≤ p} := rfl

@[simp, grind =]
theorem mem_prodLexFinsuppIntFiltration_iff (p : ℕ ×ₗ ℕ) (x : (ℕ × ℕ) →₀ ℤ) :
    x ∈ prodLexFinsuppIntFiltration p ↔
      (x.support : Set (ℕ × ℕ)) ⊆ {q : ℕ × ℕ | toLex q ≤ p} := Iff.rfl

/-- `Submodule.prodLexFinsuppIntFiltration` is monotone along `ℕ ×ₗ ℕ`, exhaustive, and strictly
separates `(0, 1)` and `(1, 0)` across the limit jump. -/
theorem prodLexFinsuppIntFiltration_monotone_and_iSup_eq_top :
    Monotone prodLexFinsuppIntFiltration ∧ ⨆ p, prodLexFinsuppIntFiltration p = ⊤ ∧
      Finsupp.single (1, 0) (1 : ℤ) ∈ prodLexFinsuppIntFiltration (toLex (1, 0)) ∧
      Finsupp.single (1, 0) (1 : ℤ) ∉ prodLexFinsuppIntFiltration (toLex (0, 1)) := by
  refine ⟨fun _ _ hp _ hx _ hq ↦ (hx hq).trans hp, eq_top_iff.mpr fun x _ ↦ ?_,
    Finsupp.single_mem_supported ℤ 1 (le_refl (toLex (1, 0))), fun hmem ↦ ?_⟩
  · by_cases hx : x = 0
    · exact hx ▸ zero_mem _
    · have hne : (x.support.image toLex).Nonempty :=
        (Finset.nonempty_iff_ne_empty.mpr (Finsupp.support_eq_empty.not.mpr hx)).image toLex
      exact Submodule.mem_iSup_of_mem ((x.support.image toLex).max' hne) fun q hq ↦
        Finset.le_max' _ (toLex q) (Finset.mem_image_of_mem toLex (Finset.mem_coe.mp hq))
  · let e10 : (ℕ × ℕ) →₀ ℤ := Finsupp.single (1, 0) 1
    have h10 : ((1, 0) : ℕ × ℕ) ∈ e10.support := by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
      decide
    have hle : toLex ((1, 0) : ℕ × ℕ) ≤ toLex (0, 1) := hmem (Finset.mem_coe.mpr h10)
    exact not_lt_of_ge hle (Prod.Lex.toLex_lt_toLex.mpr (Or.inl Nat.zero_lt_one))

end TransfiniteWitnesses

/-! ### Saturated submodules and simultaneous adapted flag bases over PIDs -/

section SaturatedPID

private lemma eq_span_first_of_castAdd_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) {r s : ℕ} (bN : Module.Basis (Fin r) R N)
    (bM : Module.Basis (Fin (r + s)) R M) (hb : ∀ k : Fin r, bM (Fin.castAdd s k) = bN k) :
    N = Submodule.span R (bM '' {k : Fin (r + s) | k.1 < r}) := by
  have hset : bM '' {k : Fin (r + s) | k.1 < r} = Set.range (N.subtype ∘ bN) := by
    ext x
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k.1, hk⟩, (hb ⟨k.1, hk⟩).symm.trans hkx⟩,
      fun ⟨k, hkx⟩ ↦ ⟨Fin.castAdd s k, k.2, (hb k).trans hkx⟩⟩
  rw [hset, Set.range_comp, ← Submodule.map_span, bN.span_eq, Submodule.map_top,
    Submodule.range_subtype]

private lemma eq_span_finCongr_of_castAdd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) {r s d : ℕ} (bN : Module.Basis (Fin r) R N)
    (bExt : Module.Basis (Fin (r + s)) R M) (hdim : r + s = d)
    (hb : ∀ k : Fin r, bExt (Fin.castAdd s k) = bN k) :
    N = Submodule.span R {bExt.reindex (finCongr hdim) k | (k : Fin d) (_ : k.1 < r)} := by
  refine (eq_span_first_of_castAdd_eq N bN bExt hb).trans ?_
  congr 1
  ext x
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨finCongr hdim k, hk, by simpa using hkx⟩,
    fun ⟨k, hk, hkx⟩ ↦ ⟨(finCongr hdim).symm k, hk, by simpa using hkx⟩⟩

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Five-way characterization of saturated submodules of a finitely generated free module `M` over
a principal ideal domain `R`:
1. `N.IsSaturated`;
2. `Module.IsTorsionFree R (M ⧸ N)`;
3. `Module.Free R (M ⧸ N)`;
4. `N` is a direct summand of `M` (`∃ K : Submodule R M, IsCompl N K`);
5. every finite `R`-basis of `N` extends via `Fin.castAdd` to an `R`-basis of `M`. -/
theorem isSaturated_pid_tfae (N : Submodule R M) :
    List.TFAE [N.IsSaturated, Module.IsTorsionFree R (M ⧸ N), Module.Free R (M ⧸ N),
      ∃ K : Submodule R M, IsCompl N K,
      ∀ (r : ℕ) (bN : Module.Basis (Fin r) R N),
        ∃ (s : ℕ) (bM : Module.Basis (Fin (r + s)) R M),
          ∀ k : Fin r, bM (Fin.castAdd s k) = bN k] := by
  tfae_have 1 ↔ 2 := N.isSaturated_iff_isTorsionFree_quotient
  tfae_have 2 → 3 := fun htf ↦ by
    have : Module.IsTorsionFree R (M ⧸ N) := htf
    exact Module.free_of_finite_type_torsion_free'
  tfae_have 3 → 5 := fun hfree r bN ↦ by
    have : Module.Free R (M ⧸ N) := hfree
    let bQ := Module.finBasis R (M ⧸ N)
    exact ⟨Module.finrank R (M ⧸ N), TauCeti.extensionBasis N bN bQ,
      TauCeti.extensionBasis_castAdd N bN bQ⟩
  tfae_have 5 → 4 := fun hext ↦ by
    obtain ⟨r, ⟨bN⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis R M) N
    obtain ⟨s, bM, hbM⟩ := hext r bN
    let sSet : Set (Fin (r + s)) := {k | k.1 < r}
    exact ⟨Submodule.span R (bM '' sSetᶜ),
      (eq_span_first_of_castAdd_eq N bN bM hbM).symm ▸
        bM.linearIndependent.isCompl_span_image bM.span_eq isCompl_compl⟩
  tfae_have 4 → 1 := N.isSaturated_iff_exists_isCompl.mpr
  tfae_finish

/-- Over a principal ideal domain, a submodule `N` of a finitely generated free module `M` is
saturated if and only if the quotient `M ⧸ N` is free over `R`. -/
theorem isSaturated_iff_free_quotient (N : Submodule R M) :
    N.IsSaturated ↔ Module.Free R (M ⧸ N) := (isSaturated_pid_tfae N).out 1 3

/-- Over a principal ideal domain, a submodule `N` of a finitely generated free module `M` is
saturated if and only if every finite `R`-basis of `N` extends via `Fin.castAdd` to a finite
`R`-basis of `M`. -/
theorem isSaturated_iff_forall_basis_extend (N : Submodule R M) :
    N.IsSaturated ↔ ∀ (r : ℕ) (bN : Module.Basis (Fin r) R N),
      ∃ (s : ℕ) (bM : Module.Basis (Fin (r + s)) R M),
        ∀ k : Fin r, bM (Fin.castAdd s k) = bN k := (isSaturated_pid_tfae N).out 1 5

/-- Simultaneous adapted basis theorem for saturated submodule flags over a principal ideal domain:
for any monotone chain `N : Fin (m + 1) → Submodule R M` of saturated submodules of a finitely
generated free `R`-module `M`, there exists an `R`-basis `b` of `M` indexed by
`Fin (Module.finrank R M)` whose first `Module.finrank R (N t)` vectors span `N t` for every
`t : Fin (m + 1)`. -/
theorem exists_adapted_basis_of_saturated_flag {m : ℕ} (N : Fin (m + 1) → Submodule R M)
    (hN : Monotone N) (hsat : ∀ t, (N t).IsSaturated) :
    ∃ b : Module.Basis (Fin (Module.finrank R M)) R M,
      ∀ t : Fin (m + 1), N t = Submodule.span R
        {b k | (k : Fin (Module.finrank R M)) (_ : k.1 < Module.finrank R (N t))} := by
  induction m generalizing M with
  | zero =>
    have : Module.Free R (M ⧸ N 0) := (isSaturated_iff_free_quotient (N 0)).mp (hsat 0)
    let b0 := Module.finBasis R (N 0)
    let bQ := Module.finBasis R (M ⧸ N 0)
    let bExt := TauCeti.extensionBasis (N 0) b0 bQ
    have hdim : Module.finrank R (N 0) + Module.finrank R (M ⧸ N 0) = Module.finrank R M := by
      simpa using (Module.finrank_eq_card_basis bExt).symm
    refine ⟨bExt.reindex (finCongr hdim), fun t ↦ ?_⟩
    rw [Fin.eq_zero t]
    exact eq_span_finCongr_of_castAdd (N 0) b0 bExt hdim
      (TauCeti.extensionBasis_castAdd (N 0) b0 bQ)
  | succ m ih =>
    let topN : Submodule R M := N (Fin.last (m + 1))
    let N' : Fin (m + 1) → Submodule R topN := fun t ↦ (N t.castSucc).submoduleOf topN
    have hN'_mono : Monotone N' := fun _ _ hij _ hx ↦ hN (Fin.castSucc_le_castSucc_iff.mpr hij) hx
    have hN'_sat : ∀ t, (N' t).IsSaturated := fun t ↦
      Submodule.isSaturated_iff_forall_ne_zero.mpr fun _ hc _ hcy ↦
        Submodule.isSaturated_iff_forall_ne_zero.mp (hsat t.castSucc) hc hcy
    obtain ⟨bTop, hbTop⟩ := ih N' hN'_mono hN'_sat
    have : Module.Free R (M ⧸ topN) :=
      (isSaturated_iff_free_quotient topN).mp (hsat (Fin.last (m + 1)))
    let bQ := Module.finBasis R (M ⧸ topN)
    let bExt := TauCeti.extensionBasis topN bTop bQ
    have hdim : Module.finrank R topN + Module.finrank R (M ⧸ topN) = Module.finrank R M := by
      simpa using (Module.finrank_eq_card_basis bExt).symm
    let b : Module.Basis (Fin (Module.finrank R M)) R M := bExt.reindex (finCongr hdim)
    refine ⟨b, fun t ↦ ?_⟩
    rcases Fin.lastCases
      (motive := fun t ↦ t = Fin.last (m + 1) ∨ ∃ s : Fin (m + 1), t = s.castSucc)
      (Or.inl rfl) (fun s ↦ Or.inr ⟨s, rfl⟩) t with rfl | ⟨s, rfl⟩
    · exact eq_span_finCongr_of_castAdd topN bTop bExt hdim
        (TauCeti.extensionBasis_castAdd topN bTop bQ)
    · have hle : N s.castSucc ≤ topN := hN (Fin.le_last s.castSucc)
      have hfr : Module.finrank R (N' s) = Module.finrank R (N s.castSucc) :=
        (Submodule.submoduleOfEquivOfLe hle).finrank_eq
      have hmap := congrArg (Submodule.map topN.subtype) (hbTop s)
      have hmap_lhs : (N' s).map topN.subtype = N s.castSucc := by
        simpa [N', Submodule.submoduleOf] using Submodule.map_comap_eq_self (f := topN.subtype)
          (by simpa [Submodule.range_subtype] using hle)
      rw [hmap_lhs, Submodule.map_span] at hmap
      refine hmap.trans ?_
      congr 1
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        rw [hfr] at hk
        exact ⟨finCongr hdim (Fin.castAdd (Module.finrank R (M ⧸ topN)) k), hk, by simp [b, bExt]⟩
      · rintro ⟨k, hk, rfl⟩
        let k0 : Fin (Module.finrank R topN) :=
          ⟨k.1, lt_of_lt_of_le hk (Submodule.finrank_mono hle)⟩
        have hk0 : k0.1 < Module.finrank R (N' s) := by rwa [hfr]
        have hkeq : (finCongr hdim).symm k = Fin.castAdd (Module.finrank R (M ⧸ topN)) k0 := by
          ext; rfl
        refine ⟨bTop k0, ⟨k0, hk0, rfl⟩, ?_⟩
        rw [Module.Basis.reindex_apply, hkeq, TauCeti.extensionBasis_castAdd, Submodule.coe_subtype]

end SaturatedPID

/-! ### Concrete `[Nontrivial]` witnesses for saturated submodules and flags on `ℤ × ℤ` -/

section PIDWitnesses

/-- First coordinate axis `ℤ ∙ (1, 0)` inside the rank-`2` free `ℤ`-module `ℤ × ℤ`. -/
def intProdFirstAxis : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 0)}

theorem intProdFirstAxis_def : intProdFirstAxis = Submodule.span ℤ {(1, 0)} := rfl

/-- Index-`2` sublattice `ℤ ∙ (2, 0)` along the first coordinate axis inside `ℤ × ℤ`. -/
def intProdDoubledFirstAxis : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(2, 0)}

theorem intProdDoubledFirstAxis_def : intProdDoubledFirstAxis = Submodule.span ℤ {(2, 0)} := rfl

/-- Positive witness on `ℤ × ℤ`: `Submodule.intProdFirstAxis` is saturated in `ℤ × ℤ`. -/
theorem isSaturated_intProdFirstAxis : intProdFirstAxis.IsSaturated := by
  have hker : intProdFirstAxis = LinearMap.ker (LinearMap.snd ℤ ℤ ℤ) := by
    ext ⟨x, y⟩
    simp only [intProdFirstAxis_def, LinearMap.mem_ker, LinearMap.snd_apply,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ (Prod.mk.inj ha).2.symm.trans (mul_zero a),
      fun hy ↦ ⟨x, Prod.ext (mul_one x) ((mul_zero x).trans hy.symm)⟩⟩
  rw [hker]
  exact Submodule.isSaturated_iff_forall_ne_zero.mpr fun _ hc ⟨_, _⟩ hcy ↦ by
    simp only [LinearMap.mem_ker, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul,
      mul_eq_zero] at hcy ⊢
    exact hcy.resolve_left hc

/-- Negative witness on `ℤ × ℤ`: `Submodule.intProdDoubledFirstAxis` is not saturated in `ℤ × ℤ`. -/
theorem not_isSaturated_intProdDoubledFirstAxis : ¬ intProdDoubledFirstAxis.IsSaturated := by
  intro hsat
  have hmem1 : ((1, 0) : ℤ × ℤ) ∈ intProdDoubledFirstAxis :=
    Submodule.isSaturated_iff_forall_ne_zero.mp hsat (by decide : (2 : ℤ) ≠ 0)
      (Submodule.subset_span rfl)
  rw [intProdDoubledFirstAxis_def, Submodule.mem_span_singleton] at hmem1
  obtain ⟨a, ha⟩ := hmem1
  have ha1 : a * 2 = 1 := by simpa using (Prod.mk.inj ha).1
  omega

/-- Negative basis-extension witness on `ℤ × ℤ`: the `ℤ`-basis `((2, 0))` of
`Submodule.intProdDoubledFirstAxis` cannot extend to any `ℤ`-basis of `ℤ × ℤ`. -/
theorem not_forall_basis_extend_intProdDoubledFirstAxis :
    ¬ ∀ (r : ℕ) (bN : Module.Basis (Fin r) ℤ intProdDoubledFirstAxis),
        ∃ (s : ℕ) (bM : Module.Basis (Fin (r + s)) ℤ (ℤ × ℤ)),
          ∀ k : Fin r, bM (Fin.castAdd s k) = bN k :=
  fun hext ↦ not_isSaturated_intProdDoubledFirstAxis
    ((isSaturated_iff_forall_basis_extend intProdDoubledFirstAxis).mpr hext)

/-- Positive witness for `Submodule.exists_adapted_basis_of_saturated_flag` on the complete `2`-step
saturated flag `⊥ ≤ ℤ ∙ (1, 0) ≤ ⊤` in `ℤ × ℤ`. -/
theorem exists_adapted_basis_intProd_twoStepFlag :
    let flag : Fin 3 → Submodule ℤ (ℤ × ℤ) := ![⊥, intProdFirstAxis, ⊤]
    ∃ b : Module.Basis (Fin (Module.finrank ℤ (ℤ × ℤ))) ℤ (ℤ × ℤ),
      ∀ t : Fin 3, flag t = Submodule.span ℤ {b k |
        (k : Fin (Module.finrank ℤ (ℤ × ℤ))) (_ : k.1 < Module.finrank ℤ (flag t))} := by
  intro flag
  have hmono : Monotone flag := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact bot_le | exact le_top |
      exact absurd hij (by decide)
  have hsat : ∀ t : Fin 3, (flag t).IsSaturated := by
    intro t
    fin_cases t
    · refine Submodule.isSaturated_iff_forall_ne_zero.mpr fun _ hc x hcx ↦ ?_
      change _ • x ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) at hcx
      change x ∈ (⊥ : Submodule ℤ (ℤ × ℤ))
      rw [Submodule.mem_bot] at hcx ⊢
      exact (smul_eq_zero.mp hcx).resolve_left hc
    · exact isSaturated_intProdFirstAxis
    · exact Submodule.isSaturated_top
  exact exists_adapted_basis_of_saturated_flag flag hmono hsat

end PIDWitnesses

end Submodule
