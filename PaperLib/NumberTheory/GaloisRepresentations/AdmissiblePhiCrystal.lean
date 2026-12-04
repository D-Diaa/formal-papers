module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Admissible Filtered Phi-Crystals and Satake Euler Factors

Concrete linear-algebraic and p-adic valuation foundations of filtered phi-crystals over fields
following P. Colmez and J.-M. Fontaine (2000), *Construction des representations p-adiques
semi-stables*, Inventiones Mathematicae 140, 1--43, Theorem A.

## Main declarations

* `FilteredPhiCrystal`, `IsHodgeFiltration`, `IsFilteredCrystal`: filtered phi-crystal carrier and
  well-formedness predicates with bijective linearized Frobenius and bounded Hodge filtration.
* `subspaceHodgeJump`, `hodgeJump`, `hodgeEndpoint`, `IsRegularHodgeWeights`,
  `IsFiltrationSplitting`: guarded Hodge jumps, telescoping sums, slope bounds, and splittings.
* `IsPhiStable`, `subCrystal`, `newtonEndpoint`, `IsWeaklyAdmissible`,
  `mazur_eigenvalue_slope_bounds`, `isWeaklyAdmissible_subCrystal`, `directSum_slope_inheritance`:
  Frobenius stability, Newton polygon endpoint over `ℚ`, weak admissibility, and slope bounds.
* `crystalCharpoly`, `crystalInvEulerPoly`, `HasSatakeEigenbasis`, `crystalEulerFactor`,
  `supersingularRankTwoCrystal`, `ordinaryRankThreeCrystal`, `inadmissibleSlopeCrystal`: Satake
  Euler factorizations, rank-two/three weak admissibility producers, and sharpness counterexample.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AdmissiblePhiCrystal

section CrystalStructure
/-- Concrete filtered `φ`-crystal over a field `K` on a `K`-vector space `D`. -/
@[scoped ext]
structure FilteredPhiCrystal (K : Type*) [Field K]
    (D : Type*) [AddCommGroup D] [Module K D] where
  /-- Residue characteristic prime `p`. -/
  primeBase : ℕ
  /-- Unramified inertial degree `f ≥ 1`. -/
  inertiaDeg : ℕ
  /-- Linearized `K`-linear Frobenius endomorphism `φ^f`. -/
  phiLinear : D →ₗ[K] D
  /-- Decreasing integer-indexed Hodge filtration `Fil^• D`. -/
  hodgeFil : ℤ → Submodule K D
  /-- Lower filtration index `a` at and below which `Fil^h D = ⊤`. -/
  filLow : ℤ
  /-- Upper filtration index `b` at and above which `Fil^h D = ⊥`. -/
  filHigh : ℤ
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D]
/-- Bounded antitone exhaustive and separated Hodge filtration predicate on `F`. -/
def IsHodgeFiltration (F : FilteredPhiCrystal K D) : Prop :=
  F.filLow ≤ F.filHigh ∧ (∀ i j : ℤ, i ≤ j → F.hodgeFil j ≤ F.hodgeFil i) ∧
  (∀ h : ℤ, h ≤ F.filLow → F.hodgeFil h = ⊤) ∧ (∀ h : ℤ, F.filHigh ≤ h → F.hodgeFil h = ⊥)
/-- Well-formedness predicate for a filtered `φ`-crystal over `K`. -/
def IsFilteredCrystal (F : FilteredPhiCrystal K D) : Prop :=
  Nat.Prime F.primeBase ∧ 1 ≤ F.inertiaDeg ∧ LinearMap.det F.phiLinear ≠ 0 ∧ IsHodgeFiltration F
/-- Exhaustion of `hodgeFil` at `filLow`. -/
theorem hodgeFil_filLow_eq_top {F : FilteredPhiCrystal K D} (hFil : IsHodgeFiltration F) :
  F.hodgeFil F.filLow = ⊤ := hFil.2.2.1 F.filLow le_rfl
/-- Separation of `hodgeFil` at `filHigh`. -/
theorem hodgeFil_filHigh_eq_bot {F : FilteredPhiCrystal K D} (hFil : IsHodgeFiltration F) :
  F.hodgeFil F.filHigh = ⊥ := hFil.2.2.2 F.filHigh le_rfl
/-- Nonvanishing of `LinearMap.det F.phiLinear` implies bijectivity on finite-dimensional `D`. -/
theorem phiLinear_bijective_of_det_ne_zero [FiniteDimensional K D]
  (F : FilteredPhiCrystal K D) (hdet : LinearMap.det F.phiLinear ≠ 0) :
  Function.Bijective F.phiLinear := by
  have hunit : IsUnit F.phiLinear :=
    (LinearMap.isUnit_iff_isUnit_det F.phiLinear).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ⟨LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot F.phiLinear).mp hunit),
    LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top F.phiLinear).mp hunit)⟩
/-- Every finite-dimensional `IsFilteredCrystal` has bijective linearized Frobenius. -/
theorem phiLinear_bijective_of_crystal [FiniteDimensional K D]
  {F : FilteredPhiCrystal K D} (hF : IsFilteredCrystal F) : Function.Bijective F.phiLinear :=
  phiLinear_bijective_of_det_ne_zero F hF.2.2.1
end CrystalStructure

section HodgePolygon
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D]
/-- Dimension jump of the induced Hodge filtration on a subspace `W ⊆ D` at degree `h`. -/
noncomputable def subspaceHodgeJump (F : FilteredPhiCrystal K D)
  (W : Submodule K D) (h : ℤ) : ℕ :=
  Module.finrank K ↥(W ⊓ F.hodgeFil h) - Module.finrank K ↥(W ⊓ F.hodgeFil (h + 1))
/-- Ambient Hodge jump `dim_K gr^h D` at filtration degree `h`. -/
noncomputable def hodgeJump (F : FilteredPhiCrystal K D) (h : ℤ) : ℕ := subspaceHodgeJump F ⊤ h
/-- Hodge polygon endpoint `t_H(W) = ∑_{h ∈ [filLow, filHigh)} h · dim_K gr^h W`. -/
noncomputable def hodgeEndpoint (F : FilteredPhiCrystal K D) (W : Submodule K D) : ℤ :=
  ∑ h ∈ Finset.Ico F.filLow F.filHigh, h * (subspaceHodgeJump F W h : ℤ)
/-- Every subspace Hodge jump of `⊥` vanishes. -/
@[scoped simp]
theorem subspaceHodgeJump_bot (F : FilteredPhiCrystal K D) (h : ℤ) :
  subspaceHodgeJump F ⊥ h = 0 := by
  rw [subspaceHodgeJump, bot_inf_eq, bot_inf_eq, tsub_self]
/-- The Hodge endpoint of `⊥` vanishes. -/
@[scoped simp]
theorem hodgeEndpoint_bot (F : FilteredPhiCrystal K D) : hodgeEndpoint F ⊥ = 0 := by
  simp [hodgeEndpoint]
/-- Explicit dimension-difference formula for `hodgeJump F h`. -/
theorem hodgeJump_eq_finrank_sub (F : FilteredPhiCrystal K D) (h : ℤ) :
  hodgeJump F h = Module.finrank K ↥(F.hodgeFil h) - Module.finrank K ↥(F.hodgeFil (h + 1)) := by
  rw [hodgeJump, subspaceHodgeJump, top_inf_eq, top_inf_eq]
/-- Subspace Hodge jumps vanish strictly below `filLow`. -/
theorem subspaceHodgeJump_of_lt_filLow (F : FilteredPhiCrystal K D)
  (hFil : IsHodgeFiltration F) (W : Submodule K D) {h : ℤ} (hh : h < F.filLow) :
  subspaceHodgeJump F W h = 0 := by
  rw [subspaceHodgeJump, hFil.2.2.1 h (le_of_lt hh), hFil.2.2.1 (h + 1) (by omega), tsub_self]
/-- Subspace Hodge jumps vanish at and above `filHigh`. -/
theorem subspaceHodgeJump_of_filHigh_le (F : FilteredPhiCrystal K D)
  (hFil : IsHodgeFiltration F) (W : Submodule K D) {h : ℤ} (hh : F.filHigh ≤ h) :
  subspaceHodgeJump F W h = 0 := by
  rw [subspaceHodgeJump, hFil.2.2.2 h hh, hFil.2.2.2 (h + 1) (by omega), tsub_self]
/-- Window invariance of `hodgeEndpoint` over any wider interval `[a, b)`. -/
theorem hodgeEndpoint_eq_sum_Ico {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) (W : Submodule K D) {a b : ℤ}
  (ha : a ≤ F.filLow) (hb : F.filHigh ≤ b) :
  ∑ h ∈ Finset.Ico a b, h * (subspaceHodgeJump F W h : ℤ) = hodgeEndpoint F W := by
  have hFil := hF.2.2.2
  symm
  apply Finset.sum_subset (Finset.Ico_subset_Ico ha hb)
  intro h _ hhNotMem
  rw [Finset.mem_Ico] at hhNotMem
  push Not at hhNotMem
  by_cases hlt : h < F.filLow
  · rw [subspaceHodgeJump_of_lt_filLow F hFil W hlt]
    simp
  · rw [subspaceHodgeJump_of_filHigh_le F hFil W (hhNotMem (not_lt.mp hlt))]
    simp
/-- Complementary pair `(U, V)` splitting `hodgeFil` step-by-step. -/
def IsFiltrationSplitting (F : FilteredPhiCrystal K D) (U V : Submodule K D) : Prop :=
  IsCompl U V ∧ ∀ h : ℤ, (U ⊓ F.hodgeFil h) ⊔ (V ⊓ F.hodgeFil h) = F.hodgeFil h
end HodgePolygon

section FiniteDimHodgePolygon
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
/-- Antitone `hodgeFil` implies `finrank(W ⊓ Fil^{h+1} D) ≤ finrank(W ⊓ Fil^h D)`. -/
theorem finrank_inf_hodgeFil_succ_le (F : FilteredPhiCrystal K D)
  (hanti : ∀ i j : ℤ, i ≤ j → F.hodgeFil j ≤ F.hodgeFil i) (W : Submodule K D) (h : ℤ) :
  Module.finrank K ↥(W ⊓ F.hodgeFil (h + 1)) ≤ Module.finrank K ↥(W ⊓ F.hodgeFil h) :=
  Submodule.finrank_mono (inf_le_inf_left W (hanti h (h + 1) (by omega)))
/-- Guarded integer cast of `subspaceHodgeJump` without truncation. -/
theorem subspaceHodgeJump_cast_int (F : FilteredPhiCrystal K D)
  (hanti : ∀ i j : ℤ, i ≤ j → F.hodgeFil j ≤ F.hodgeFil i) (W : Submodule K D) (h : ℤ) :
  (subspaceHodgeJump F W h : ℤ) = (Module.finrank K ↥(W ⊓ F.hodgeFil h) : ℤ) -
  (Module.finrank K ↥(W ⊓ F.hodgeFil (h + 1)) : ℤ) :=
  Nat.cast_sub (finrank_inf_hodgeFil_succ_le F hanti W h)
private theorem sum_Ico_antitone_nat_aux (g : ℤ → ℕ) (hg : ∀ k : ℤ, g (k + 1) ≤ g k) (a : ℤ) :
  ∀ n : ℕ, (∑ k ∈ Finset.Ico a (a + n), (g k - g (k + 1))) + g (a + n) = g a
  | 0 => by rw [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add]
  | n + 1 => by
    have hsplit : Finset.Ico a (a + ↑(n + 1)) = insert (a + ↑n) (Finset.Ico a (a + ↑n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotMem : (a + (n : ℤ)) ∉ Finset.Ico a (a + ↑n) := by simp
    have hcast : a + ↑(n + 1) = a + (n : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one, add_assoc]
    have hih := sum_Ico_antitone_nat_aux g hg a n
    have hstep := hg (a + n)
    rw [hsplit, Finset.sum_insert hnotMem, hcast]
    omega
private theorem sum_Ico_antitone_sub (g : ℤ → ℕ) (hg : ∀ k : ℤ, g (k + 1) ≤ g k)
  {a b : ℤ} (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  have haux := sum_Ico_antitone_nat_aux g hg a (b - a).toNat
  rw [← hb] at haux
  omega
/-- Telescoping sum of `subspaceHodgeJump` over any interval `[a, b)` with `a ≤ b`. -/
theorem sum_Ico_subspaceHodgeJump (F : FilteredPhiCrystal K D)
  (hanti : ∀ i j : ℤ, i ≤ j → F.hodgeFil j ≤ F.hodgeFil i)
  (W : Submodule K D) {a b : ℤ} (hab : a ≤ b) : ∑ h ∈ Finset.Ico a b, subspaceHodgeJump F W h =
  Module.finrank K ↥(W ⊓ F.hodgeFil a) - Module.finrank K ↥(W ⊓ F.hodgeFil b) :=
  sum_Ico_antitone_sub (fun k ↦ Module.finrank K ↥(W ⊓ F.hodgeFil k))
    (finrank_inf_hodgeFil_succ_le F hanti W) hab
/-- Telescoping dimension identity `∑ h ∈ [filLow, filHigh), subspaceHodgeJump F W h = dim W`. -/
theorem sum_subspaceHodgeJump_eq_finrank {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) (W : Submodule K D) :
  ∑ h ∈ Finset.Ico F.filLow F.filHigh, subspaceHodgeJump F W h = Module.finrank K ↥W := by
  have hFil := hF.2.2.2
  rw [sum_Ico_subspaceHodgeJump F hFil.2.1 W hFil.1, hodgeFil_filLow_eq_top hFil,
    hodgeFil_filHigh_eq_bot hFil, inf_top_eq, inf_bot_eq, finrank_bot, tsub_zero]
/-- Ambient Hodge jump sum `∑ h ∈ [filLow, filHigh), hodgeJump F h = dim D`. -/
theorem sum_hodgeJump_eq_finrank {F : FilteredPhiCrystal K D} (hF : IsFilteredCrystal F) :
  ∑ h ∈ Finset.Ico F.filLow F.filHigh, hodgeJump F h = Module.finrank K D :=
  (sum_subspaceHodgeJump_eq_finrank hF ⊤).trans (finrank_top K D)
/-- Refined Hodge endpoint lower bound `m * dim W ≤ hodgeEndpoint F W` when `W ≤ Fil^m D`. -/
theorem le_hodgeEndpoint_of_le_hodgeFil {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) (W : Submodule K D) {m : ℤ} (hW : W ≤ F.hodgeFil m) :
  m * (Module.finrank K ↥W : ℤ) ≤ hodgeEndpoint F W := by
  have hFil := hF.2.2.2
  rw [← sum_subspaceHodgeJump_eq_finrank hF W, Nat.cast_sum, Finset.mul_sum, hodgeEndpoint]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hlt : h < m
  · rw [subspaceHodgeJump, inf_eq_left.mpr (le_trans hW (hFil.2.1 h m (le_of_lt hlt))),
      inf_eq_left.mpr (le_trans hW (hFil.2.1 (h + 1) m (by omega))), tsub_self,
      Nat.cast_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (not_lt.mp hlt) (Nat.cast_nonneg _)
/-- Lower slope bound `filLow * dim W ≤ hodgeEndpoint F W`. -/
theorem filLow_mul_finrank_le_hodgeEndpoint {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) (W : Submodule K D) :
  F.filLow * (Module.finrank K ↥W : ℤ) ≤ hodgeEndpoint F W :=
  le_hodgeEndpoint_of_le_hodgeFil hF W (hodgeFil_filLow_eq_top hF.2.2.2 ▸ le_top)
/-- Upper slope bound `hodgeEndpoint F W ≤ (filHigh - 1) * dim W`. -/
theorem hodgeEndpoint_le_pred_filHigh_mul {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) (W : Submodule K D) :
  hodgeEndpoint F W ≤ (F.filHigh - 1) * (Module.finrank K ↥W : ℤ) := by
  rw [← sum_subspaceHodgeJump_eq_finrank hF W, Nat.cast_sum, Finset.mul_sum, hodgeEndpoint]
  refine Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmem := Finset.mem_Ico.mp hh
  omega
/-- Regular Hodge--Tate weight tuple in canonical strictly increasing order (`StrictMono`). -/
def IsRegularHodgeWeights (F : FilteredPhiCrystal K D) {n : ℕ} (weights : Fin n → ℤ) : Prop :=
  StrictMono weights ∧ Module.finrank K D = n ∧
    (∀ i : Fin n, F.filLow ≤ weights i ∧ weights i < F.filHigh) ∧
    (∀ i : Fin n, hodgeJump F (weights i) = 1)
/-- Outside the range of a regular Hodge weight tuple, every ambient Hodge jump vanishes. -/
theorem hodgeJump_eq_zero_of_notMem_range {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) {n : ℕ} {weights : Fin n → ℤ}
  (hreg : IsRegularHodgeWeights F weights) {h : ℤ} (hh : h ∉ Set.range weights) :
  hodgeJump F h = 0 := by
  by_cases hmem : h ∈ Finset.Ico F.filLow F.filHigh
  · let S : Finset ℤ := Finset.univ.image weights
    have hsub : S ⊆ Finset.Ico F.filLow F.filHigh := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Ico.mpr (hreg.2.2.1 i)
    have hsumS : ∑ x ∈ S, hodgeJump F x = n := by
      rw [Finset.sum_image (fun i _ j _ hij ↦ hreg.1.injective hij)]
      simp [hreg.2.2.2]
    have hsumAll : ∑ x ∈ Finset.Ico F.filLow F.filHigh, hodgeJump F x = n :=
      (sum_hodgeJump_eq_finrank hF).trans hreg.2.1
    have hsdiff : ∑ x ∈ Finset.Ico F.filLow F.filHigh \ S, hodgeJump F x = 0 := by
      have hadd := Finset.sum_sdiff hsub (f := fun x ↦ hodgeJump F x)
      omega
    have hhS : h ∉ S := fun hInS ↦ by
      rcases Finset.mem_image.mp hInS with ⟨i, _, rfl⟩
      exact hh ⟨i, rfl⟩
    exact Finset.sum_eq_zero_iff.mp hsdiff h (Finset.mem_sdiff.mpr ⟨hmem, hhS⟩)
  · rw [Finset.mem_Ico] at hmem
    push Not at hmem
    by_cases hlt : h < F.filLow
    · exact subspaceHodgeJump_of_lt_filLow F hF.2.2.2 ⊤ hlt
    · exact subspaceHodgeJump_of_filHigh_le F hF.2.2.2 ⊤ (hmem (not_lt.mp hlt))
/-- For regular Hodge--Tate weights `weights`, `hodgeEndpoint F ⊤ = ∑ i, weights i`. -/
theorem hodgeEndpoint_top_of_regularWeights {F : FilteredPhiCrystal K D}
  (hF : IsFilteredCrystal F) {n : ℕ} {weights : Fin n → ℤ}
  (hreg : IsRegularHodgeWeights F weights) : hodgeEndpoint F ⊤ = ∑ i : Fin n, weights i := by
  let S : Finset ℤ := Finset.univ.image weights
  have hsub : S ⊆ Finset.Ico F.filLow F.filHigh := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_Ico.mpr (hreg.2.2.1 i)
  have hEndpoint : hodgeEndpoint F ⊤ = ∑ x ∈ S, x * (hodgeJump F x : ℤ) := by
    symm
    refine Finset.sum_subset hsub fun x _ hxNotS ↦ ?_
    rw [hodgeJump_eq_zero_of_notMem_range hF hreg
      (fun ⟨i, hi⟩ ↦ hxNotS (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)),
      Nat.cast_zero, mul_zero]
  rw [hEndpoint, Finset.sum_image (fun i _ j _ hij ↦ hreg.1.injective hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hreg.2.2.2 i, Nat.cast_one, mul_one]
/-- Additivity of `subspaceHodgeJump` on `U ⊔ V` when `Disjoint U V` and `hodgeFil` distributes. -/
theorem subspaceHodgeJump_sup_of_distrib {F : FilteredPhiCrystal K D}
  (hanti : ∀ i j : ℤ, i ≤ j → F.hodgeFil j ≤ F.hodgeFil i) {U V : Submodule K D}
  (hdisj : Disjoint U V)
  (hdist : ∀ k : ℤ, (U ⊓ F.hodgeFil k) ⊔ (V ⊓ F.hodgeFil k) = (U ⊔ V) ⊓ F.hodgeFil k) (h : ℤ) :
  subspaceHodgeJump F (U ⊔ V) h = subspaceHodgeJump F U h + subspaceHodgeJump F V h := by
  have hdim : ∀ k : ℤ, Module.finrank K ↥((U ⊔ V) ⊓ F.hodgeFil k) =
    Module.finrank K ↥(U ⊓ F.hodgeFil k) + Module.finrank K ↥(V ⊓ F.hodgeFil k) := fun k ↦ by
    have hinf : (U ⊓ F.hodgeFil k) ⊓ (V ⊓ F.hodgeFil k) = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf inf_le_left inf_le_left) (le_of_eq hdisj.eq_bot))
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ F.hodgeFil k) (V ⊓ F.hodgeFil k)
    rwa [hdist k, hinf, finrank_bot, add_zero] at hgrass
  have hleU := finrank_inf_hodgeFil_succ_le F hanti U h
  have hleV := finrank_inf_hodgeFil_succ_le F hanti V h
  have hk := hdim h
  have hkSucc := hdim (h + 1)
  unfold subspaceHodgeJump
  omega
/-- Additivity of `hodgeEndpoint` on `U ⊔ V` when `Disjoint U V` and `hodgeFil` distributes. -/
theorem hodgeEndpoint_sup_of_distrib {F : FilteredPhiCrystal K D} (hF : IsFilteredCrystal F)
  {U V : Submodule K D} (hdisj : Disjoint U V)
  (hdist : ∀ k : ℤ, (U ⊓ F.hodgeFil k) ⊔ (V ⊓ F.hodgeFil k) = (U ⊔ V) ⊓ F.hodgeFil k) :
  hodgeEndpoint F (U ⊔ V) = hodgeEndpoint F U + hodgeEndpoint F V := by
  unfold hodgeEndpoint
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [subspaceHodgeJump_sup_of_distrib hF.2.2.2.2.1 hdisj hdist h, Nat.cast_add, mul_add]
/-- Ambient Hodge endpoint additivity across `IsFiltrationSplitting F U V`. -/
theorem hodgeEndpoint_top_of_splitting {F : FilteredPhiCrystal K D} (hF : IsFilteredCrystal F)
  {U V : Submodule K D} (hsplit : IsFiltrationSplitting F U V) :
  hodgeEndpoint F ⊤ = hodgeEndpoint F U + hodgeEndpoint F V := by
  have hsup : U ⊔ V = ⊤ := hsplit.1.codisjoint.eq_top
  rw [← hsup]
  exact hodgeEndpoint_sup_of_distrib hF hsplit.1.disjoint fun k ↦ by
    rw [hsup, top_inf_eq]
    exact hsplit.2 k
end FiniteDimHodgePolygon

section PhiStability
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D]
/-- A submodule `W ⊆ D` is stable under the linearized Frobenius endomorphism `F.phiLinear`. -/
def IsPhiStable (F : FilteredPhiCrystal K D) (W : Submodule K D) : Prop :=
  ∀ x ∈ W, F.phiLinear x ∈ W
/-- The zero submodule is `φ`-stable. -/
@[scoped simp]
theorem isPhiStable_bot (F : FilteredPhiCrystal K D) : IsPhiStable F ⊥ := by
  intro x hx
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]
/-- The ambient space `⊤` is `φ`-stable. -/
@[scoped simp]
theorem isPhiStable_top (F : FilteredPhiCrystal K D) : IsPhiStable F ⊤ :=
  fun _ _ ↦ Submodule.mem_top
/-- Supremum of two `φ`-stable submodules is `φ`-stable. -/
theorem isPhiStable_sup {F : FilteredPhiCrystal K D} {U V : Submodule K D}
  (hU : IsPhiStable F U) (hV : IsPhiStable F V) : IsPhiStable F (U ⊔ V) := by
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (hU u hu) (hV v hv)
/-- Infimum of two `φ`-stable submodules is `φ`-stable. -/
theorem isPhiStable_inf {F : FilteredPhiCrystal K D} {U V : Submodule K D}
  (hU : IsPhiStable F U) (hV : IsPhiStable F V) : IsPhiStable F (U ⊓ V) :=
  fun x hx ↦ ⟨hU x hx.1, hV x hx.2⟩
/-- The `K`-line spanned by a `φ`-eigenvector is `φ`-stable. -/
theorem isPhiStable_span_singleton {F : FilteredPhiCrystal K D} {v : D} {α : K}
  (heig : F.phiLinear v = α • v) : IsPhiStable F (Submodule.span K {v}) := by
  intro x hx
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  rw [map_smul, heig, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨c * α, rfl⟩
/-- Induced filtered `φ`-crystal on a `φ`-stable submodule `W ⊆ D`. -/
def subCrystal (F : FilteredPhiCrystal K D) (W : Submodule K D)
  (hW : IsPhiStable F W) : FilteredPhiCrystal K ↥W :=
  { primeBase := F.primeBase, inertiaDeg := F.inertiaDeg, phiLinear := F.phiLinear.restrict hW,
    hodgeFil := fun h ↦ (F.hodgeFil h).comap W.subtype, filLow := F.filLow, filHigh := F.filHigh }
/-- Scoped `Fact (Nat.Prime ...)` inheritance for `subCrystal`. -/
scoped instance instPrimeSubCrystal (F : FilteredPhiCrystal K D)
  [hp : Fact (Nat.Prime F.primeBase)] (W : Submodule K D) (hW : IsPhiStable F W) :
  Fact (Nat.Prime (subCrystal F W hW).primeBase) := hp
private def subtypeMapEquiv (W : Submodule K D) (U : Submodule K ↥W) :
  ↥U ≃ₗ[K] ↥(U.map W.subtype) :=
  { toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩,
    invFun := fun y ↦
      let uSub : ↥W := ⟨y.1, by rcases y.2 with ⟨u, _, h⟩
                                exact h ▸ u.2⟩
      ⟨uSub, by rcases y.2 with ⟨u, hu, h⟩
                exact (Subtype.ext h : u = uSub) ▸ hu⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Hodge endpoint of `U ⊆ W` inside `subCrystal F W hW` matches `U.map W.subtype ⊆ D`. -/
theorem hodgeEndpoint_subCrystal_eq (F : FilteredPhiCrystal K D)
  (W : Submodule K D) (hW : IsPhiStable F W) (U : Submodule K ↥W) :
  hodgeEndpoint (subCrystal F W hW) U = hodgeEndpoint F (U.map W.subtype) := by
  have hfinEq : ∀ k : ℤ, Module.finrank K ↥(U ⊓ (subCrystal F W hW).hodgeFil k) =
    Module.finrank K ↥(U.map W.subtype ⊓ F.hodgeFil k) := fun k ↦ by
    have hmapEq : (U ⊓ (subCrystal F W hW).hodgeFil k).map W.subtype =
      U.map W.subtype ⊓ F.hodgeFil k := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_inf, subCrystal, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact ⟨fun ⟨u, ⟨huU, huF⟩, hux⟩ ↦ ⟨⟨u, huU, hux⟩, hux ▸ huF⟩,
        fun ⟨⟨u, huU, hux⟩, hxF⟩ ↦ ⟨u, ⟨huU, hux.symm ▸ hxF⟩, hux⟩⟩
    rw [LinearEquiv.finrank_eq (subtypeMapEquiv W (U ⊓ (subCrystal F W hW).hodgeFil k)), hmapEq]
  unfold hodgeEndpoint subspaceHodgeJump
  exact Finset.sum_congr rfl fun h _ ↦ by rw [hfinEq h, hfinEq (h + 1)]
end PhiStability

section FiniteDimPhiStability
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
/-- Nonvanishing of `LinearMap.det F.phiLinear` implies nonvanishing determinant on `W`. -/
theorem det_restrict_ne_zero (F : FilteredPhiCrystal K D) (W : Submodule K D)
  (hdet : LinearMap.det F.phiLinear ≠ 0) (hW : IsPhiStable F W) :
  LinearMap.det (F.phiLinear.restrict hW) ≠ 0 :=
  left_ne_zero_of_mul ((LinearMap.det_eq_det_mul_det W F.phiLinear hW) ▸ hdet)
/-- Bijectivity of `F.phiLinear.restrict hW` whenever `LinearMap.det F.phiLinear ≠ 0`. -/
theorem bijective_restrict_of_det_ne_zero (F : FilteredPhiCrystal K D) (W : Submodule K D)
  (hdet : LinearMap.det F.phiLinear ≠ 0) (hW : IsPhiStable F W) :
  Function.Bijective (F.phiLinear.restrict hW) := by
  have hunit : IsUnit (F.phiLinear.restrict hW) := (LinearMap.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_restrict_ne_zero F W hdet hW))
  exact ⟨LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit),
    LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hunit)⟩
/-- Any `φ`-stable submodule `W` of an `IsFilteredCrystal` inherits `IsFilteredCrystal`. -/
theorem isFilteredCrystal_subCrystal {F : FilteredPhiCrystal K D} (hF : IsFilteredCrystal F)
  (W : Submodule K D) (hW : IsPhiStable F W) : IsFilteredCrystal (subCrystal F W hW) :=
  ⟨hF.1, hF.2.1, det_restrict_ne_zero F W hF.2.2.1 hW, hF.2.2.2.1,
    fun i j hij _ hx ↦ hF.2.2.2.2.1 i j hij hx,
    fun h hh ↦ by ext x
                  simp [subCrystal, hF.2.2.2.2.2.1 h hh],
    fun h hh ↦ by ext x
                  simp [subCrystal, hF.2.2.2.2.2.2 h hh]⟩
/-- Determinant factorization across complementary `φ`-stable subspaces `IsCompl U V`. -/
theorem det_phiLinear_of_isCompl (F : FilteredPhiCrystal K D) {U V : Submodule K D}
  (hcompl : IsCompl U V) (hU : IsPhiStable F U) (hV : IsPhiStable F V) :
  LinearMap.det F.phiLinear =
  LinearMap.det (F.phiLinear.restrict hU) * LinearMap.det (F.phiLinear.restrict hV) := by
  let e : (D ⧸ U) ≃ₗ[K] ↥V := Submodule.quotientEquivOfIsCompl U V hcompl
  have hconj : (e : (D ⧸ U) →ₗ[K] ↥V) ∘ₗ (U.mapQ U F.phiLinear hU) ∘ₗ
    (e.symm : ↥V →ₗ[K] (D ⧸ U)) = F.phiLinear.restrict hV := by
    ext ⟨v, hv⟩
    have hsymm : e.symm ⟨v, hv⟩ = Submodule.Quotient.mk v := e.injective
      ((LinearEquiv.apply_symm_apply e ⟨v, hv⟩).trans
      (Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl ⟨v, hv⟩).symm)
    have hmk : (U.mapQ U F.phiLinear hU) (e.symm ⟨v, hv⟩) =
      Submodule.Quotient.mk (F.phiLinear v) := by
      rw [hsymm]
      rfl
    have heval : e (Submodule.Quotient.mk (F.phiLinear v)) = ⟨F.phiLinear v, hV v hv⟩ :=
      Submodule.quotientEquivOfIsCompl_apply_mk_right hcompl ⟨F.phiLinear v, hV v hv⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hmk, heval]
    rfl
  rw [LinearMap.det_eq_det_mul_det U F.phiLinear hU,
    ← LinearMap.det_conj (U.mapQ U F.phiLinear hU) e, hconj]
/-- Determinant factorization on `U ⊔ V` for disjoint `φ`-stable subspaces `Disjoint U V`. -/
theorem det_restrict_sup_of_disjoint (F : FilteredPhiCrystal K D) {U V : Submodule K D}
  (hdisj : Disjoint U V) (hU : IsPhiStable F U) (hV : IsPhiStable F V) :
  LinearMap.det (F.phiLinear.restrict (isPhiStable_sup hU hV)) =
  LinearMap.det (F.phiLinear.restrict hU) * LinearMap.det (F.phiLinear.restrict hV) := by
  let FS : FilteredPhiCrystal K ↥(U ⊔ V) := subCrystal F (U ⊔ V) (isPhiStable_sup hU hV)
  let U' : Submodule K ↥(U ⊔ V) := U.comap (U ⊔ V).subtype
  let V' : Submodule K ↥(U ⊔ V) := V.comap (U ⊔ V).subtype
  have hU' : IsPhiStable FS U' := fun x hx ↦ hU x.1 hx
  have hV' : IsPhiStable FS V' := fun x hx ↦ hV x.1 hx
  have hdisj' : Disjoint U' V' := Submodule.disjoint_def.mpr fun x hxU hxV ↦
    Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 hxU hxV)
  have hcodisj' : Codisjoint U' V' := codisjoint_iff_le_sup.mpr fun ⟨x, hx⟩ _ ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    exact Submodule.add_mem_sup (s := (⟨u, Submodule.mem_sup_left hu⟩ : ↥(U ⊔ V))) hu
      (t := (⟨v, Submodule.mem_sup_right hv⟩ : ↥(U ⊔ V))) hv
  let eU : ↥U' ≃ₗ[K] ↥U :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩,
      invFun := fun u ↦ ⟨⟨u.1, Submodule.mem_sup_left u.2⟩, u.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eV : ↥V' ≃ₗ[K] ↥V :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩,
      invFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_right v.2⟩, v.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdetU : LinearMap.det (FS.phiLinear.restrict hU') =
    LinearMap.det (F.phiLinear.restrict hU) := by
    rw [← LinearMap.det_conj (FS.phiLinear.restrict hU') eU]
    rfl
  have hdetV : LinearMap.det (FS.phiLinear.restrict hV') =
    LinearMap.det (F.phiLinear.restrict hV) := by
    rw [← LinearMap.det_conj (FS.phiLinear.restrict hV') eV]
    rfl
  change LinearMap.det FS.phiLinear = _
  rw [det_phiLinear_of_isCompl FS ⟨hdisj', hcodisj'⟩ hU' hV', hdetU, hdetV]
end FiniteDimPhiStability

section NewtonEndpoint
variable {D : Type*} [AddCommGroup D] [Module ℚ D]
/-- Newton polygon endpoint `t_N(W) = v_p(det(φ^f|_W)) / f` of a `φ`-stable subspace `W ⊆ D`. -/
noncomputable def newtonEndpoint (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  (W : Submodule ℚ D) (hW : IsPhiStable F W) : ℚ :=
  (Padic.valuation ((LinearMap.det (F.phiLinear.restrict hW) : ℚ) : Padic F.primeBase) : ℚ) /
  (F.inertiaDeg : ℚ)
private theorem newtonEndpoint_eq_padicValRat (F : FilteredPhiCrystal ℚ D)
  [Fact (Nat.Prime F.primeBase)] (W : Submodule ℚ D) (hW : IsPhiStable F W) :
  newtonEndpoint F W hW =
  (padicValRat F.primeBase (LinearMap.det (F.phiLinear.restrict hW)) : ℚ) / (F.inertiaDeg : ℚ) := by
  rw [newtonEndpoint, Padic.valuation_ratCast]
/-- The Newton endpoint of `⊥` vanishes. -/
@[scoped simp]
theorem newtonEndpoint_bot (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)] :
  newtonEndpoint F ⊥ (isPhiStable_bot F) = 0 := by
  have hdet : LinearMap.det (F.phiLinear.restrict (isPhiStable_bot F)) = 1 :=
    LinearMap.det_eq_one_of_subsingleton (F.phiLinear.restrict (isPhiStable_bot F))
  rw [newtonEndpoint_eq_padicValRat, hdet, padicValRat.one, Int.cast_zero, zero_div]
/-- Total Newton endpoint `t_N(⊤)` equals `v_p(det F.phiLinear) / F.inertiaDeg`. -/
theorem newtonEndpoint_top (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)] :
  newtonEndpoint F ⊤ (isPhiStable_top F) =
  (padicValRat F.primeBase (LinearMap.det F.phiLinear) : ℚ) / (F.inertiaDeg : ℚ) := by
  have hdet : LinearMap.det (F.phiLinear.restrict (isPhiStable_top F)) =
    LinearMap.det F.phiLinear := by
    rw [← LinearMap.det_conj (F.phiLinear.restrict (isPhiStable_top F)) Submodule.topEquiv]
    rfl
  rw [newtonEndpoint_eq_padicValRat, hdet]
/-- On a 1-dimensional `φ`-eigenspace `ℚ · v` (`v ≠ 0`) with nonzero eigenvalue `α ≠ 0`,
the restricted determinant is nonzero and `newtonEndpoint` equals `v_p(α) / f`. -/
theorem newtonEndpoint_span_singleton (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  {v : D} (hv : v ≠ 0) {α : ℚ} (hα : α ≠ 0) (heig : F.phiLinear v = α • v) :
  LinearMap.det (F.phiLinear.restrict (isPhiStable_span_singleton heig)) ≠ 0 ∧
  newtonEndpoint F (Submodule.span ℚ {v}) (isPhiStable_span_singleton heig) =
  (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) := by
  let W : Submodule ℚ D := Submodule.span ℚ {v}
  have hW : IsPhiStable F W := isPhiStable_span_singleton heig
  let e : ↥W ≃ₗ[ℚ] ℚ := (LinearEquiv.toSpanNonzeroSingleton ℚ D v hv).symm
  have hevalOne : e ((F.phiLinear.restrict hW) (e.symm 1)) = α := by
    have hsymmOne : e.symm 1 = ⟨v, Submodule.mem_span_singleton_self v⟩ :=
      LinearEquiv.toSpanNonzeroSingleton_one ℚ D v hv
    have hmap : (F.phiLinear.restrict hW) (e.symm 1) = e.symm α := by
      ext
      change F.phiLinear (e.symm 1 : D) = (LinearEquiv.toSpanNonzeroSingleton ℚ D v hv α : D)
      rw [hsymmOne, LinearEquiv.toSpanNonzeroSingleton_apply]
      exact heig
    rw [hmap, LinearEquiv.apply_symm_apply]
  have hdet : LinearMap.det (F.phiLinear.restrict hW) = α := by
    rw [← LinearMap.det_conj (F.phiLinear.restrict hW) e, LinearMap.det_ring]
    exact hevalOne
  exact ⟨hdet ▸ hα, by rw [newtonEndpoint_eq_padicValRat, hdet]⟩
/-- Newton endpoint of `U ⊆ W` inside `subCrystal F W hW` matches `U.map W.subtype ⊆ D`. -/
theorem newtonEndpoint_subCrystal_eq (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  (W : Submodule ℚ D) (hW : IsPhiStable F W)
  (U : Submodule ℚ ↥W) (hU : IsPhiStable (subCrystal F W hW) U) :
  newtonEndpoint (subCrystal F W hW) U hU = newtonEndpoint F (U.map W.subtype) (fun _ hy ↦ by
  rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
  exact ⟨(subCrystal F W hW).phiLinear u, hU u hu, rfl⟩) := by
  have hUMap : IsPhiStable F (U.map W.subtype) := fun _ hy ↦ by
    rcases Submodule.mem_map.mp hy with ⟨u, hu, rfl⟩
    exact ⟨(subCrystal F W hW).phiLinear u, hU u hu, rfl⟩
  have hdet : LinearMap.det ((subCrystal F W hW).phiLinear.restrict hU) =
    LinearMap.det (F.phiLinear.restrict hUMap) := by
    rw [← LinearMap.det_conj ((subCrystal F W hW).phiLinear.restrict hU) (subtypeMapEquiv W U)]
    rfl
  change (Padic.valuation ((LinearMap.det ((subCrystal F W hW).phiLinear.restrict hU) : ℚ) :
    Padic F.primeBase) : ℚ) / (F.inertiaDeg : ℚ) = _
  rw [hdet]
  rfl
private theorem newtonEndpoint_congr (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  {U V : Submodule ℚ D} (hUV : U = V) (hU : IsPhiStable F U) (hV : IsPhiStable F V) :
  newtonEndpoint F U hU = newtonEndpoint F V hV := by
  subst hUV
  rfl
end NewtonEndpoint

section WeakAdmissibility
variable {D : Type*} [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
/-- Additivity of `newtonEndpoint` across a complementary `φ`-stable direct sum `D = U ⊕ V`. -/
theorem newtonEndpoint_top_of_isCompl (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  (hdet : LinearMap.det F.phiLinear ≠ 0) {U V : Submodule ℚ D} (hcompl : IsCompl U V)
  (hU : IsPhiStable F U) (hV : IsPhiStable F V) :
  newtonEndpoint F ⊤ (isPhiStable_top F) = newtonEndpoint F U hU + newtonEndpoint F V hV := by
  rw [newtonEndpoint_top, newtonEndpoint_eq_padicValRat, newtonEndpoint_eq_padicValRat,
    det_phiLinear_of_isCompl F hcompl hU hV,
    padicValRat.mul (det_restrict_ne_zero F U hdet hU) (det_restrict_ne_zero F V hdet hV),
    Int.cast_add, add_div]
/-- Additivity of `newtonEndpoint` on `U ⊔ V` for disjoint `φ`-stable subspaces `Disjoint U V`. -/
theorem newtonEndpoint_sup_of_disjoint (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)]
  (hdet : LinearMap.det F.phiLinear ≠ 0) {U V : Submodule ℚ D} (hdisj : Disjoint U V)
  (hU : IsPhiStable F U) (hV : IsPhiStable F V) :
  newtonEndpoint F (U ⊔ V) (isPhiStable_sup hU hV) =
  newtonEndpoint F U hU + newtonEndpoint F V hV := by
  rw [newtonEndpoint_eq_padicValRat, newtonEndpoint_eq_padicValRat, newtonEndpoint_eq_padicValRat,
    det_restrict_sup_of_disjoint F hdisj hU hV,
    padicValRat.mul (det_restrict_ne_zero F U hdet hU) (det_restrict_ne_zero F V hdet hV),
    Int.cast_add, add_div]
/-- Colmez--Fontaine weak admissibility of a filtered `φ`-crystal of rank `≥ 2` over `ℚ`. -/
def IsWeaklyAdmissible (F : FilteredPhiCrystal ℚ D) [Fact (Nat.Prime F.primeBase)] : Prop :=
  IsFilteredCrystal F ∧ 2 ≤ Module.finrank ℚ D ∧
  newtonEndpoint F ⊤ (isPhiStable_top F) = (hodgeEndpoint F ⊤ : ℚ) ∧
  ∀ (W : Submodule ℚ D) (hW : IsPhiStable F W), (hodgeEndpoint F W : ℚ) ≤ newtonEndpoint F W hW
private theorem finrank_span_singleton {V : Type*} [AddCommGroup V] [Module ℚ V]
  {v : V} (hv : v ≠ 0) : Module.finrank ℚ ↥(Submodule.span ℚ {v}) = 1 := by
  have heq := LinearEquiv.finrank_eq (LinearEquiv.toSpanNonzeroSingleton ℚ V v hv)
  rw [Module.finrank_self ℚ] at heq
  exact heq.symm
/-- Refined Mazur--Colmez--Fontaine lower bound: `v ∈ Fil^m D` implies `m ≤ v_p(α) / f`. -/
theorem le_slope_of_eigenvector_mem_fil {F : FilteredPhiCrystal ℚ D} [Fact (Nat.Prime F.primeBase)]
  (hWA : IsWeaklyAdmissible F) {v : D} (hv : v ≠ 0) {α : ℚ} (hα : α ≠ 0)
  (heig : F.phiLinear v = α • v) {m : ℤ} (hmem : v ∈ F.hodgeFil m) :
  (m : ℚ) ≤ (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) := by
  let W : Submodule ℚ D := Submodule.span ℚ {v}
  have hhodge : m ≤ hodgeEndpoint F W := by
    have hle := le_hodgeEndpoint_of_le_hodgeFil hWA.1 W
      ((Submodule.span_singleton_le_iff_mem v (F.hodgeFil m)).mpr hmem)
    rw [finrank_span_singleton hv, Nat.cast_one, mul_one] at hle
    exact hle
  have hwaW := hWA.2.2.2 W (isPhiStable_span_singleton heig)
  rw [(newtonEndpoint_span_singleton F hv hα heig).2] at hwaW
  exact le_trans (by exact_mod_cast hhodge) hwaW
/-- Mazur--Colmez--Fontaine window lower bound `filLow ≤ v_p(α) / f`. -/
theorem filLow_le_slope_of_eigenvector {F : FilteredPhiCrystal ℚ D} [Fact (Nat.Prime F.primeBase)]
  (hWA : IsWeaklyAdmissible F) {v : D} (hv : v ≠ 0) {α : ℚ} (hα : α ≠ 0)
  (heig : F.phiLinear v = α • v) :
  (F.filLow : ℚ) ≤ (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) :=
  le_slope_of_eigenvector_mem_fil hWA hv hα heig
    (hodgeFil_filLow_eq_top hWA.1.2.2.2 ▸ Submodule.mem_top)
private theorem exists_phiStable_hyperplane {F : FilteredPhiCrystal ℚ D}
  {v : D} (hv : v ≠ 0) {α : ℚ} (heig : F.phiLinear v = α • v) :
  ∃ (H : Submodule ℚ D) (hH : IsPhiStable F H), Module.finrank ℚ ↥H + 1 = Module.finrank ℚ D ∧
  LinearMap.det (H.mapQ H F.phiLinear hH) = α := by
  let shifted : D →ₗ[ℚ] D := F.phiLinear - LinearMap.lsmul ℚ D α
  have hnotInj : ¬ Function.Injective shifted := fun hinj ↦ hv (hinj ((show shifted v = 0 by
      change F.phiLinear v - α • v = 0
      rw [heig, sub_self]).trans (map_zero shifted).symm))
  have hnotSurj : ¬ Function.Surjective shifted := by rwa [← LinearMap.injective_iff_surjective]
  rcases not_forall.mp hnotSurj with ⟨w, hwNotRange⟩
  let R : Submodule ℚ D := LinearMap.range shifted
  have hwNotMem : w ∉ R := fun hw ↦ hwNotRange (LinearMap.mem_range.mp hw)
  let qVec : D ⧸ R := R.mkQ w
  have hqNe : qVec ≠ 0 := fun hz ↦ hwNotMem ((Submodule.Quotient.mk_eq_zero R).mp hz)
  rcases Submodule.exists_isCompl (Submodule.span ℚ {qVec}) with ⟨C, hcomplC⟩
  let projSpan : (D ⧸ R) →ₗ[ℚ] ↥(Submodule.span ℚ {qVec}) :=
    (LinearMap.fst ℚ ↥(Submodule.span ℚ {qVec}) ↥C) ∘ₗ
      ((Submodule.prodEquivOfIsCompl (Submodule.span ℚ {qVec}) C hcomplC).symm :
        (D ⧸ R) →ₗ[ℚ] (↥(Submodule.span ℚ {qVec}) × ↥C))
  let coordSpan : ↥(Submodule.span ℚ {qVec}) ≃ₗ[ℚ] ℚ :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ (D ⧸ R) qVec hqNe).symm
  let func : D →ₗ[ℚ] ℚ := (coordSpan : ↥(Submodule.span ℚ {qVec}) →ₗ[ℚ] ℚ) ∘ₗ projSpan ∘ₗ R.mkQ
  have hfuncW : func w = 1 := by
    have hqMem : qVec ∈ Submodule.span ℚ {qVec} := Submodule.mem_span_singleton_self qVec
    have hproj : projSpan qVec = ⟨qVec, hqMem⟩ := by
      change ((Submodule.prodEquivOfIsCompl _ C hcomplC).symm
        (⟨qVec, hqMem⟩ : ↥(Submodule.span ℚ {qVec}))).1 = ⟨qVec, hqMem⟩
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change coordSpan (projSpan qVec) = 1
    rw [hproj]
    exact coordSpan.symm.injective ((LinearEquiv.symm_apply_apply coordSpan _).trans
      (LinearEquiv.toSpanNonzeroSingleton_one ℚ (D ⧸ R) qVec hqNe).symm)
  have hsurjFunc : Function.Surjective func := fun c ↦
    ⟨c • w, by rw [map_smul, hfuncW, smul_eq_mul, mul_one]⟩
  let H : Submodule ℚ D := LinearMap.ker func
  have hRleH : R ≤ H := fun x hx ↦ LinearMap.mem_ker.mpr (by
    change coordSpan (projSpan (R.mkQ x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr hx, map_zero, map_zero])
  have hH : IsPhiStable F H := fun x hx ↦ by
    simpa [shifted] using H.add_mem (hRleH (LinearMap.mem_range_self shifted x)) (H.smul_mem α hx)
  let eQuot : (D ⧸ H) ≃ₗ[ℚ] ℚ := LinearMap.quotKerEquivOfSurjective func hsurjFunc
  refine ⟨H, hH, ?_, ?_⟩
  · have hrr := LinearMap.finrank_range_add_finrank_ker func
    rw [LinearMap.range_eq_top.mpr hsurjFunc, finrank_top ℚ ℚ, Module.finrank_self ℚ] at hrr
    change Module.finrank ℚ ↥(LinearMap.ker func) + 1 = Module.finrank ℚ D
    omega
  · have hsymmOne : eQuot.symm 1 = Submodule.Quotient.mk w :=
      eQuot.injective ((LinearEquiv.apply_symm_apply eQuot 1).trans hfuncW.symm)
    rw [← LinearMap.det_conj (H.mapQ H F.phiLinear hH) eQuot, LinearMap.det_ring]
    change eQuot ((H.mapQ H F.phiLinear hH) (eQuot.symm 1)) = α
    rw [hsymmOne]
    change func (F.phiLinear w) = α
    have hdiffZero : func (F.phiLinear w - α • w) = 0 :=
      LinearMap.mem_ker.mp (hRleH (LinearMap.mem_range_self shifted w))
    have hsub : func (F.phiLinear w) - α * func w = 0 := by
      simpa [map_sub, map_smul, smul_eq_mul] using hdiffZero
    rw [hfuncW, mul_one] at hsub
    linarith
/-- Mazur--Colmez--Fontaine window upper bound `v_p(α) / f ≤ filHigh - 1`. -/
theorem slope_le_pred_filHigh_of_eigenvector {F : FilteredPhiCrystal ℚ D}
  [Fact (Nat.Prime F.primeBase)] (hWA : IsWeaklyAdmissible F)
  {v : D} (hv : v ≠ 0) {α : ℚ} (hα : α ≠ 0) (heig : F.phiLinear v = α • v) :
  (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) ≤ (F.filHigh - 1 : ℚ) := by
  have hF := hWA.1
  have hFil := hF.2.2.2
  rcases exists_phiStable_hyperplane hv heig with ⟨H, hH, hcodim, hdetQuot⟩
  have hdetH := det_restrict_ne_zero F H hF.2.2.1 hH
  have hnewtonRel : newtonEndpoint F ⊤ (isPhiStable_top F) =
    newtonEndpoint F H hH + (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) := by
    rw [newtonEndpoint_top, newtonEndpoint_eq_padicValRat F H hH,
      LinearMap.det_eq_det_mul_det H F.phiLinear hH, hdetQuot,
      padicValRat.mul hdetH hα, Int.cast_add, add_div]
  let qDim : ℤ → ℕ := fun k ↦ Module.finrank ℚ ↥(H ⊔ F.hodgeFil k) - Module.finrank ℚ ↥H
  have hqAnti : ∀ k : ℤ, qDim (k + 1) ≤ qDim k := fun k ↦ by
    have hmono := Submodule.finrank_mono (sup_le_sup_left (hFil.2.1 k (k + 1) (by omega)) H)
    change Module.finrank ℚ ↥(H ⊔ F.hodgeFil (k + 1)) - Module.finrank ℚ ↥H ≤
      Module.finrank ℚ ↥(H ⊔ F.hodgeFil k) - Module.finrank ℚ ↥H
    omega
  have hjumpDiff : ∀ k : ℤ, (hodgeJump F k : ℤ) - (subspaceHodgeJump F H k : ℤ) =
    ((qDim k - qDim (k + 1) : ℕ) : ℤ) := fun k ↦ by
    have hgCur := Submodule.finrank_sup_add_finrank_inf_eq H (F.hodgeFil k)
    have hgNext := Submodule.finrank_sup_add_finrank_inf_eq H (F.hodgeFil (k + 1))
    have hleH := Submodule.finrank_mono (le_sup_left : H ≤ H ⊔ F.hodgeFil k)
    have hleHNext := Submodule.finrank_mono (le_sup_left : H ≤ H ⊔ F.hodgeFil (k + 1))
    have hcastTop := subspaceHodgeJump_cast_int F hFil.2.1 ⊤ k
    rw [top_inf_eq, top_inf_eq] at hcastTop
    have hcastSub := subspaceHodgeJump_cast_int F hFil.2.1 H k
    rw [hodgeJump, hcastTop, hcastSub, Nat.cast_sub (hqAnti k),
      show (qDim k : ℤ) = (Module.finrank ℚ ↥(H ⊔ F.hodgeFil k) : ℤ) -
      (Module.finrank ℚ ↥H : ℤ) from Nat.cast_sub hleH,
      show (qDim (k + 1) : ℤ) = (Module.finrank ℚ ↥(H ⊔ F.hodgeFil (k + 1)) : ℤ) -
      (Module.finrank ℚ ↥H : ℤ) from Nat.cast_sub hleHNext]
    omega
  have hsumQ : ∑ k ∈ Finset.Ico F.filLow F.filHigh, (qDim k - qDim (k + 1)) = 1 := by
    rw [sum_Ico_antitone_sub qDim hqAnti hFil.1]
    have hqLow : qDim F.filLow = Module.finrank ℚ D - Module.finrank ℚ ↥H := by
      change Module.finrank ℚ ↥(H ⊔ F.hodgeFil F.filLow) - Module.finrank ℚ ↥H = _
      rw [hodgeFil_filLow_eq_top hFil, sup_top_eq, finrank_top]
    have hqHigh : qDim F.filHigh = 0 := by
      change Module.finrank ℚ ↥(H ⊔ F.hodgeFil F.filHigh) - Module.finrank ℚ ↥H = 0
      rw [hodgeFil_filHigh_eq_bot hFil, sup_bot_eq, tsub_self]
    rw [hqLow, hqHigh]
    omega
  have hhodgeDiff : hodgeEndpoint F ⊤ - hodgeEndpoint F H ≤ F.filHigh - 1 := by
    have hsubEq : hodgeEndpoint F ⊤ - hodgeEndpoint F H =
      ∑ k ∈ Finset.Ico F.filLow F.filHigh, k * ((qDim k - qDim (k + 1) : ℕ) : ℤ) := by
      unfold hodgeEndpoint
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show subspaceHodgeJump F ⊤ k = hodgeJump F k from rfl, ← mul_sub, hjumpDiff k]
    rw [hsubEq]
    calc
      ∑ k ∈ Finset.Ico F.filLow F.filHigh, k * ((qDim k - qDim (k + 1) : ℕ) : ℤ) ≤
          (F.filHigh - 1) *
            ∑ k ∈ Finset.Ico F.filLow F.filHigh, ((qDim k - qDim (k + 1) : ℕ) : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (by have := Finset.mem_Ico.mp hk
              omega) (Nat.cast_nonneg _)
      _ = F.filHigh - 1 := by rw [← Nat.cast_sum, hsumQ, Nat.cast_one, mul_one]
  have hwaH := hWA.2.2.2 H hH
  have htopEq := hWA.2.2.1
  have hhodgeCast : (hodgeEndpoint F ⊤ : ℚ) - (hodgeEndpoint F H : ℚ) ≤ (F.filHigh - 1 : ℚ) := by
    exact_mod_cast hhodgeDiff
  linarith
/-- Mazur--Colmez--Fontaine Eigenvalue Slope Inequality `filLow ≤ v_p(α) / f ≤ filHigh - 1`. -/
theorem mazur_eigenvalue_slope_bounds {F : FilteredPhiCrystal ℚ D} [Fact (Nat.Prime F.primeBase)]
  (hWA : IsWeaklyAdmissible F) {v : D} (hv : v ≠ 0) {α : ℚ} (hα : α ≠ 0)
  (heig : F.phiLinear v = α • v) :
  (F.filLow : ℚ) ≤ (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) ∧
  (padicValRat F.primeBase α : ℚ) / (F.inertiaDeg : ℚ) ≤ (F.filHigh - 1 : ℚ) :=
  ⟨filLow_le_slope_of_eigenvector hWA hv hα heig,
    slope_le_pred_filHigh_of_eigenvector hWA hv hα heig⟩
/-- Sub-crystal inheritance: any `φ`-stable `W ⊆ D` of rank `≥ 2` with `t_N(W) = t_H(W)` inside a
weakly admissible crystal `F` is itself `IsWeaklyAdmissible`. -/
theorem isWeaklyAdmissible_subCrystal {F : FilteredPhiCrystal ℚ D} [Fact (Nat.Prime F.primeBase)]
  (hWA : IsWeaklyAdmissible F) (W : Submodule ℚ D) (hW : IsPhiStable F W)
  (hrank : 2 ≤ Module.finrank ℚ ↥W) (heq : newtonEndpoint F W hW = (hodgeEndpoint F W : ℚ)) :
  IsWeaklyAdmissible (subCrystal F W hW) := by
  have hmapTop : (⊤ : Submodule ℚ ↥W).map W.subtype = W := by
    ext x
    simp
  have htopH : hodgeEndpoint (subCrystal F W hW) ⊤ = hodgeEndpoint F W := by
    rw [hodgeEndpoint_subCrystal_eq F W hW ⊤, hmapTop]
  have htopN : newtonEndpoint (subCrystal F W hW) ⊤ (isPhiStable_top (subCrystal F W hW)) =
    newtonEndpoint F W hW := by
    rw [newtonEndpoint_subCrystal_eq F W hW ⊤ (isPhiStable_top (subCrystal F W hW))]
    exact newtonEndpoint_congr F hmapTop _ hW
  refine ⟨isFilteredCrystal_subCrystal hWA.1 W hW, hrank, by rw [htopN, htopH, heq], fun U hU ↦ ?_⟩
  rw [hodgeEndpoint_subCrystal_eq F W hW U, newtonEndpoint_subCrystal_eq F W hW U hU]
  exact hWA.2.2.2 (U.map W.subtype) _
/-- Exact direct-sum slope inheritance across a `φ`-stable `IsFiltrationSplitting F U V`. -/
theorem directSum_slope_inheritance {F : FilteredPhiCrystal ℚ D} [Fact (Nat.Prime F.primeBase)]
  (hWA : IsWeaklyAdmissible F) {U V : Submodule ℚ D} (hsplit : IsFiltrationSplitting F U V)
  (hU : IsPhiStable F U) (hV : IsPhiStable F V)
  (heqU : newtonEndpoint F U hU = (hodgeEndpoint F U : ℚ)) :
  newtonEndpoint F V hV = (hodgeEndpoint F V : ℚ) ∧
  (∀ (W : Submodule ℚ D) (hW : IsPhiStable F W),
  (W ≤ U ∨ W ≤ V) → (hodgeEndpoint F W : ℚ) ≤ newtonEndpoint F W hW) := by
  have hsumN := newtonEndpoint_top_of_isCompl F hWA.1.2.2.1 hsplit.1 hU hV
  have hsumH : (hodgeEndpoint F ⊤ : ℚ) = (hodgeEndpoint F U : ℚ) + (hodgeEndpoint F V : ℚ) := by
    exact_mod_cast hodgeEndpoint_top_of_splitting hWA.1 hsplit
  have htopEq := hWA.2.2.1
  exact ⟨by linarith, fun W hW _ ↦ hWA.2.2.2 W hW⟩
end WeakAdmissibility

section SatakeDefs
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D]
/-- `B : Module.Basis (Fin n) K D` diagonalizes `F.phiLinear` with Satake parameters `satake`. -/
def HasSatakeEigenbasis {n : ℕ} (F : FilteredPhiCrystal K D)
  (B : Module.Basis (Fin n) K D) (satake : Fin n → K) : Prop :=
  ∀ i : Fin n, F.phiLinear (B i) = satake i • B i
private theorem toMatrix_eq_diagonal_of_satakeEigenbasis {n : ℕ}
  (F : FilteredPhiCrystal K D) (B : Module.Basis (Fin n) K D)
  (satake : Fin n → K) (hsat : HasSatakeEigenbasis F B satake) :
  LinearMap.toMatrix B B F.phiLinear = Matrix.diagonal satake := by
  ext i j
  rw [LinearMap.toMatrix_apply, hsat j, map_smul, B.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]
/-- Unramified complex crystalline local Euler factor `L_p(F, s)`. -/
noncomputable def crystalEulerFactor {n : ℕ} (F : FilteredPhiCrystal K D)
  (satake : Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ i : Fin n, (1 - satake i * (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s)))⁻¹
/-- Guarded nonvanishing of `(primeBase : ℂ) ^ (-inertiaDeg * s)` and `crystalEulerFactor`. -/
theorem crystalEulerFactor_ne_zero {n : ℕ} (F : FilteredPhiCrystal K D)
  (satake : Fin n → ℂ) (s : ℂ) (hp : 2 ≤ F.primeBase)
  (hvan : ∀ i : Fin n, 1 - satake i * (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s) ≠ 0) :
  (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s) ≠ 0 ∧ crystalEulerFactor F satake s ≠ 0 := by
  have hpNe : (F.primeBase : ℂ) ≠ 0 := by exact_mod_cast (show F.primeBase ≠ 0 by omega)
  exact ⟨by rw [Complex.cpow_def_of_ne_zero hpNe]
            exact Complex.exp_ne_zero _,
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hvan i)⟩
end SatakeDefs

section SatakePolynomials
variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
/-- Characteristic polynomial `det(X · I - φ^f)` of the linearized Frobenius on `F`. -/
noncomputable def crystalCharpoly (F : FilteredPhiCrystal K D) : Polynomial K :=
  F.phiLinear.charpoly
/-- Reciprocal crystalline Euler polynomial `P(F, X) = det(I - X · φ^f)`. -/
noncomputable def crystalInvEulerPoly (F : FilteredPhiCrystal K D) : Polynomial K :=
  (crystalCharpoly F).reverse
/-- Matrix determinant formula for `crystalInvEulerPoly F` in any finite `K`-basis `B` of `D`. -/
theorem crystalInvEulerPoly_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
  (F : FilteredPhiCrystal K D) (B : Module.Basis ι K D) : crystalInvEulerPoly F =
  (1 - (Polynomial.X : Polynomial K) •
  (LinearMap.toMatrix B B F.phiLinear).map Polynomial.C).det := by
  rw [crystalInvEulerPoly, crystalCharpoly, ← LinearMap.charpoly_toMatrix F.phiLinear B,
    Matrix.reverse_charpoly, Matrix.charpolyRev]
/-- Basis invariance of `(1 - X • (toMatrix B B F.phiLinear).map C).det` across finite bases. -/
theorem crystalInvEulerPoly_basis_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (F : FilteredPhiCrystal K D) (B : Module.Basis ι K D) (B' : Module.Basis κ K D) :
  (1 - (Polynomial.X : Polynomial K) •
  (LinearMap.toMatrix B B F.phiLinear).map Polynomial.C).det =
  (1 - (Polynomial.X : Polynomial K) •
  (LinearMap.toMatrix B' B' F.phiLinear).map Polynomial.C).det := by
  rw [← crystalInvEulerPoly_eq_det F B, ← crystalInvEulerPoly_eq_det F B']
/-- Constant term normalization `eval 0 (crystalInvEulerPoly F) = 1`. -/
@[scoped simp]
theorem eval_zero_crystalInvEulerPoly (F : FilteredPhiCrystal K D) :
  Polynomial.eval 0 (crystalInvEulerPoly F) = 1 :=
  crystalInvEulerPoly_eq_det F (Module.finBasis K D) ▸ Matrix.eval_charpolyRev
/-- Characteristic polynomial factorization `∏ i, (X - C (satake i))` in a Satake eigenbasis. -/
theorem crystalCharpoly_of_eigenbasis {n : ℕ}
  (F : FilteredPhiCrystal K D) (B : Module.Basis (Fin n) K D)
  (satake : Fin n → K) (hsat : HasSatakeEigenbasis F B satake) :
  crystalCharpoly F = ∏ i : Fin n, (Polynomial.X - Polynomial.C (satake i)) := by
  rw [crystalCharpoly, ← LinearMap.charpoly_toMatrix F.phiLinear B,
    toMatrix_eq_diagonal_of_satakeEigenbasis F B satake hsat, Matrix.charpoly_diagonal]
/-- Reciprocal Euler polynomial factorization `∏ i, (1 - C (satake i) * X)` in a Satake basis. -/
theorem crystalInvEulerPoly_of_eigenbasis {n : ℕ}
  (F : FilteredPhiCrystal K D) (B : Module.Basis (Fin n) K D)
  (satake : Fin n → K) (hsat : HasSatakeEigenbasis F B satake) :
  crystalInvEulerPoly F = ∏ i : Fin n, (1 - Polynomial.C (satake i) * Polynomial.X) := by
  rw [crystalInvEulerPoly_eq_det F B, toMatrix_eq_diagonal_of_satakeEigenbasis F B satake hsat]
  have hdiag : (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • (Matrix.diagonal satake).map Polynomial.C =
    Matrix.diagonal (fun i : Fin n ↦ 1 - Polynomial.C (satake i) * Polynomial.X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, mul_comm, Matrix.diagonal_apply_eq]
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply_ne _ hij, map_zero, smul_zero, sub_zero,
      Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, Matrix.det_diagonal]
end SatakePolynomials

section SatakeRationalEuler
/-- Unramified Satake matching over `ℚ`: evaluating `crystalInvEulerPoly F` at `p^{-f s} ∈ ℂ`
yields the reciprocal of `crystalEulerFactor`. -/
theorem crystalEulerFactor_mul_aeval_eq_one {D : Type*} [AddCommGroup D] [Module ℚ D]
  [FiniteDimensional ℚ D] {n : ℕ} (F : FilteredPhiCrystal ℚ D)
  (B : Module.Basis (Fin n) ℚ D) (satake : Fin n → ℚ)
  (hsat : HasSatakeEigenbasis F B satake) (s : ℂ) (hp : 2 ≤ F.primeBase) (hvan : ∀ i : Fin n,
  1 - (satake i : ℂ) * (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s) ≠ 0) :
  (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s) ≠ 0 ∧
  crystalEulerFactor F (fun i ↦ (satake i : ℂ)) s *
  Polynomial.aeval ((F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s))
  (crystalInvEulerPoly F) = 1 := by
  have hpowNe := (crystalEulerFactor_ne_zero F (fun i ↦ (satake i : ℂ)) s hp hvan).1
  have hprodNe : ∏ i : Fin n,
    (1 - (satake i : ℂ) * (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hvan i
  have haeval : Polynomial.aeval ((F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s))
    (crystalInvEulerPoly F) =
    ∏ i : Fin n, (1 - (satake i : ℂ) * (F.primeBase : ℂ) ^ (-(F.inertiaDeg : ℂ) * s)) := by
    rw [crystalInvEulerPoly_of_eigenbasis F B satake hsat, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  refine ⟨hpowNe, ?_⟩
  rw [haeval, crystalEulerFactor, inv_mul_cancel₀ hprodNe]
end SatakeRationalEuler

section GroundProducers
private theorem finrank_ker_proj {n : ℕ} (i : Fin (n + 1)) :
  Module.finrank ℚ ↥(LinearMap.ker (LinearMap.proj i : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ)) = n := by
  let pMap : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
  have hsurj : Function.Surjective pMap := fun c ↦ ⟨fun _ ↦ c, rfl⟩
  have hrr := LinearMap.finrank_range_add_finrank_ker pMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top ℚ ℚ, Module.finrank_self ℚ,
    Module.finrank_fin_fun] at hrr
  change Module.finrank ℚ ↥(LinearMap.ker pMap) = n
  omega
private theorem padicValRat_three_self : padicValRat 3 (3 : ℚ) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)]
/-- Irreducible rank-two supersingular filtered `φ`-crystal over `ℚ` (`p = 3`, `f = 1`). -/
noncomputable def supersingularRankTwoCrystal : FilteredPhiCrystal ℚ (Fin 2 → ℚ) :=
  { primeBase := 3, inertiaDeg := 1,
    phiLinear := Matrix.toLin' (Matrix.of ![![(0 : ℚ), -3], ![1, 3]]),
    hodgeFil := fun h ↦ if h ≤ 0 then ⊤
      else if h = 1 then LinearMap.ker (LinearMap.proj (1 : Fin 2)) else ⊥,
    filLow := 0, filHigh := 2 }
/-- Scoped primality instance `Nat.Prime 3` for `supersingularRankTwoCrystal`. -/
scoped instance instPrimeSupersingular :
  Fact (Nat.Prime supersingularRankTwoCrystal.primeBase) := ⟨by decide⟩
private theorem det_supersingular_eq : LinearMap.det supersingularRankTwoCrystal.phiLinear = 3 := by
  dsimp only [supersingularRankTwoCrystal]
  rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
  norm_num
/-- Well-formed filtered `φ`-crystal certification for `supersingularRankTwoCrystal`. -/
theorem isFilteredCrystal_supersingular : IsFilteredCrystal supersingularRankTwoCrystal := by
  refine ⟨by decide, by decide, det_supersingular_eq ▸ by norm_num, by decide, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [supersingularRankTwoCrystal]
    split_ifs
    all_goals first | exact le_rfl | exact le_top | exact bot_le | omega
  · intro h hh
    dsimp only [supersingularRankTwoCrystal] at hh ⊢
    simp [hh]
  · intro h hh
    dsimp only [supersingularRankTwoCrystal] at hh ⊢
    simp [show ¬ h ≤ 0 by omega, show h ≠ 1 by omega]
/-- Decreasing exhaustive Hodge filtration certification for `supersingularRankTwoCrystal`. -/
theorem isHodgeFiltration_supersingular : IsHodgeFiltration supersingularRankTwoCrystal :=
  isFilteredCrystal_supersingular.2.2.2
/-- Non-scalar certification: `supersingularRankTwoCrystal.phiLinear` is not a scalar operator. -/
theorem supersingular_phiLinear_nonscalar :
  ∀ c : ℚ, ∃ v : Fin 2 → ℚ, supersingularRankTwoCrystal.phiLinear v ≠ c • v := fun c ↦ by
  refine ⟨![(1 : ℚ), 0], fun heq ↦ ?_⟩
  have hval := congr_fun heq 1
  dsimp only [supersingularRankTwoCrystal] at hval
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
  norm_num at hval
/-- Irreducibility: `φ`-stable subspaces of `supersingularRankTwoCrystal` equal `⊥` or `⊤`. -/
theorem eq_bot_or_top_of_stable_supersingular
  (W : Submodule ℚ (Fin 2 → ℚ)) (hW : IsPhiStable supersingularRankTwoCrystal W) :
  W = ⊥ ∨ W = ⊤ := by
  have hle : Module.finrank ℚ ↥W ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  rcases (by omega :
    Module.finrank ℚ ↥W = 0 ∨ Module.finrank ℚ ↥W = 1 ∨ Module.finrank ℚ ↥W = 2) with
    hzero | hone | htwo
  · exact Or.inl (Submodule.finrank_eq_zero.mp hzero)
  · exfalso
    have hneBot : W ≠ ⊥ := fun hb ↦ by
      rw [hb, finrank_bot] at hone
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hneBot with ⟨u, huW, huNe⟩
    have hspanEq : Submodule.span ℚ {u} = W :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u W).mpr huW)
        ((finrank_span_singleton huNe).trans hone.symm)
    rcases Submodule.mem_span_singleton.mp (hspanEq.symm ▸ hW u huW) with ⟨c, hc⟩
    have hcZero : c * u 0 = -3 * u 1 := by
      have h0 := congr_fun hc 0
      dsimp only [supersingularRankTwoCrystal] at h0
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hcOne : c * u 1 = u 0 + 3 * u 1 := by
      have h1 := congr_fun hc 1
      dsimp only [supersingularRankTwoCrystal] at h1
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hquad : (c ^ 2 - 3 * c + 3) * u 1 = 0 := by linear_combination hcZero + c * hcOne
    have hpos : 0 < c ^ 2 - 3 * c + 3 := by nlinarith [sq_nonneg (2 * c - 3)]
    have huOne : u 1 = 0 := (mul_eq_zero.mp hquad).resolve_left (ne_of_gt hpos)
    rw [huOne, mul_zero, mul_zero, add_zero] at hcOne
    exact huNe (by
      ext i
      fin_cases i
      · exact hcOne.symm
      · exact huOne)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [htwo, Module.finrank_fin_fun]))
/-- `supersingularRankTwoCrystal` has regular Hodge--Tate weights `(0, 1)`. -/
theorem isRegularWeights_supersingular :
  IsRegularHodgeWeights supersingularRankTwoCrystal ![0, 1] := by
  refine ⟨fun i j hij ↦ ?_, Module.finrank_fin_fun ℚ, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    all_goals
      fin_cases j
      all_goals first | decide | exact absurd hij (by decide)
  · fin_cases i
    all_goals decide
  · fin_cases i
    · rw [hodgeJump_eq_finrank_sub]
      change Module.finrank ℚ ↥(supersingularRankTwoCrystal.hodgeFil 0) -
        Module.finrank ℚ ↥(supersingularRankTwoCrystal.hodgeFil 1) = 1
      rw [show supersingularRankTwoCrystal.hodgeFil 0 = ⊤ from rfl,
        show supersingularRankTwoCrystal.hodgeFil 1 =
        LinearMap.ker (LinearMap.proj (1 : Fin 2)) from rfl,
        finrank_top, Module.finrank_fin_fun, finrank_ker_proj (1 : Fin 2)]
    · rw [hodgeJump_eq_finrank_sub]
      change Module.finrank ℚ ↥(supersingularRankTwoCrystal.hodgeFil 1) -
        Module.finrank ℚ ↥(supersingularRankTwoCrystal.hodgeFil 2) = 1
      rw [show supersingularRankTwoCrystal.hodgeFil 1 =
        LinearMap.ker (LinearMap.proj (1 : Fin 2)) from rfl,
        show supersingularRankTwoCrystal.hodgeFil 2 = ⊥ from rfl,
        finrank_ker_proj (1 : Fin 2), finrank_bot]
/-- Closed weak-admissibility certification for `supersingularRankTwoCrystal`. -/
theorem isWeaklyAdmissible_supersingular : IsWeaklyAdmissible supersingularRankTwoCrystal := by
  have hF := isFilteredCrystal_supersingular
  have htopH : hodgeEndpoint supersingularRankTwoCrystal ⊤ = 1 := by
    rw [hodgeEndpoint_top_of_regularWeights hF isRegularWeights_supersingular, Fin.sum_univ_two]
    rfl
  have htopN : newtonEndpoint supersingularRankTwoCrystal ⊤
    (isPhiStable_top supersingularRankTwoCrystal) = 1 := by
    rw [newtonEndpoint_top, det_supersingular_eq]
    change (padicValRat 3 (3 : ℚ) : ℚ) / 1 = 1
    rw [padicValRat_three_self]
    norm_num
  refine ⟨hF, by rw [Module.finrank_fin_fun], ?_, fun W hW ↦ ?_⟩
  · rw [htopN, htopH]
    norm_num
  · rcases eq_bot_or_top_of_stable_supersingular W hW with rfl | rfl
    · simp
    · change (hodgeEndpoint supersingularRankTwoCrystal ⊤ : ℚ) ≤
        newtonEndpoint supersingularRankTwoCrystal ⊤ (isPhiStable_top _)
      rw [htopN, htopH]
      norm_num
/-- Explicit reciprocal Euler polynomial `1 - 3X + 3X^2` of `supersingularRankTwoCrystal`. -/
theorem crystalInvEulerPoly_supersingular : crystalInvEulerPoly supersingularRankTwoCrystal =
  1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
  let B := Pi.basisFun ℚ (Fin 2)
  rw [crystalInvEulerPoly_eq_det supersingularRankTwoCrystal B]
  have hmat : LinearMap.toMatrix B B supersingularRankTwoCrystal.phiLinear =
    Matrix.of ![![(0 : ℚ), -3], ![1, 3]] := by
    ext i j
    fin_cases i
    all_goals
      fin_cases j
      all_goals
        dsimp only [B, supersingularRankTwoCrystal]
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmat, Matrix.det_fin_two]
  have h01 : (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  dsimp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Matrix.one_apply_eq, Matrix.one_apply_eq, h01, h10]
  simp only [smul_eq_mul, map_zero, map_neg, map_one, map_ofNat]
  ring
/-- Ordinary rank-three filtered `φ`-crystal over `ℚ` (`p = 5`, `f = 2`). -/
noncomputable def ordinaryRankThreeCrystal : FilteredPhiCrystal ℚ (Fin 3 → ℚ) :=
  { primeBase := 5, inertiaDeg := 2,
    phiLinear := Matrix.toLin' (Matrix.diagonal ![(1 : ℚ), 25, 625]),
    hodgeFil := fun h ↦ if h ≤ 0 then ⊤
      else if h = 1 then LinearMap.ker (LinearMap.proj (0 : Fin 3))
      else if h = 2 then
        LinearMap.ker (LinearMap.proj (0 : Fin 3)) ⊓ LinearMap.ker (LinearMap.proj (1 : Fin 3))
      else ⊥,
    filLow := 0, filHigh := 3 }
/-- Scoped primality instance `Nat.Prime 5` for `ordinaryRankThreeCrystal`. -/
scoped instance instPrimeOrdinary :
  Fact (Nat.Prime ordinaryRankThreeCrystal.primeBase) := ⟨by decide⟩
/-- First coordinate eigenline `ℚ · (1, 0, 0)` of slope `0` in `ordinaryRankThreeCrystal`. -/
def ordinaryZeroLine : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {(Pi.single 0 1 : Fin 3 → ℚ)}
private def ordinaryCoordLine (j : Fin 3) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ {(Pi.single j 1 : Fin 3 → ℚ)}
/-- Complementary rank-two `φ`-stable plane `{v | v 0 = 0}` in `ordinaryRankThreeCrystal`. -/
def ordinaryUpperPlane : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj (0 : Fin 3))
/-- `ordinaryUpperPlane` is `φ`-stable under `ordinaryRankThreeCrystal`. -/
theorem isPhiStable_ordinaryUpperPlane :
  IsPhiStable ordinaryRankThreeCrystal ordinaryUpperPlane := by
  intro x hx
  have hxZero : x 0 = 0 := hx
  change (ordinaryRankThreeCrystal.phiLinear x) 0 = 0
  dsimp only [ordinaryRankThreeCrystal]
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, hxZero]
/-- Rank-two sub-crystal induced on `ordinaryUpperPlane` inside `ordinaryRankThreeCrystal`. -/
noncomputable def ordinaryUpperSubCrystal : FilteredPhiCrystal ℚ ↥ordinaryUpperPlane :=
  subCrystal ordinaryRankThreeCrystal ordinaryUpperPlane isPhiStable_ordinaryUpperPlane
/-- Scoped primality instance `Nat.Prime 5` for `ordinaryUpperSubCrystal`. -/
scoped instance instPrimeOrdinarySub :
  Fact (Nat.Prime ordinaryUpperSubCrystal.primeBase) := ⟨by decide⟩
private theorem finrank_ordinaryFil_first :
  Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 1) = 2 :=
  finrank_ker_proj (0 : Fin 3)
private theorem finrank_ordinaryFil_second :
  Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 2) = 1 := by
  let pairMap : (Fin 3 → ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (x 0, x 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hkerEq : ordinaryRankThreeCrystal.hodgeFil 2 = LinearMap.ker pairMap := by
    ext x
    change (x 0 = 0 ∧ x 1 = 0) ↔ (x 0, x 1) = (0, 0)
    simp [Prod.ext_iff]
  have hsurj : Function.Surjective pairMap := fun ⟨a, b⟩ ↦ ⟨![a, b, 0], rfl⟩
  have hrr := LinearMap.finrank_range_add_finrank_ker pairMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self ℚ,
    Module.finrank_fin_fun, ← hkerEq] at hrr
  omega
private theorem isFilteredCrystal_ordinary : IsFilteredCrystal ordinaryRankThreeCrystal := by
  have hdet : LinearMap.det ordinaryRankThreeCrystal.phiLinear = 15625 := by
    dsimp only [ordinaryRankThreeCrystal]
    rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  refine ⟨by decide, by decide, hdet ▸ by norm_num, by decide, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [ordinaryRankThreeCrystal]
    split_ifs
    all_goals first | exact le_rfl | exact le_top | exact bot_le | exact inf_le_left | omega
  · intro h hh
    dsimp only [ordinaryRankThreeCrystal] at hh ⊢
    simp [hh]
  · intro h hh
    dsimp only [ordinaryRankThreeCrystal] at hh ⊢
    have hn0 : ¬ h ≤ 0 := by omega
    have hn1 : h ≠ 1 := by omega
    have hn2 : h ≠ 2 := by omega
    simp [hn0, hn1, hn2]
/-- Non-scalar certification: `ordinaryRankThreeCrystal.phiLinear` is non-scalar on `Fin 3 → ℚ`. -/
theorem ordinary_phiLinear_nonscalar :
  ∀ c : ℚ, ∃ v : Fin 3 → ℚ, ordinaryRankThreeCrystal.phiLinear v ≠ c • v := by
  intro c
  refine ⟨![(1 : ℚ), 1, 0], fun heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  have h1 := congr_fun heq 1
  dsimp only [ordinaryRankThreeCrystal] at h0 h1
  simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith
/-- Standard basis of `Fin 3 → ℚ` is a Satake eigenbasis of `ordinaryRankThreeCrystal`. -/
theorem hasSatakeEigenbasis_ordinary :
  HasSatakeEigenbasis ordinaryRankThreeCrystal (Pi.basisFun ℚ (Fin 3)) ![(1 : ℚ), 25, 625] := by
  intro i
  ext j
  dsimp only [ordinaryRankThreeCrystal]
  simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.basisFun_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]
/-- `ordinaryRankThreeCrystal` has regular Hodge--Tate weights `(0, 1, 2)`. -/
theorem isRegularWeights_ordinary :
  IsRegularHodgeWeights ordinaryRankThreeCrystal ![0, 1, 2] := by
  refine ⟨fun i j hij ↦ ?_, Module.finrank_fin_fun ℚ, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    all_goals
      fin_cases j
      all_goals first | decide | exact absurd hij (by decide)
  · fin_cases i
    all_goals decide
  · fin_cases i
    · rw [hodgeJump_eq_finrank_sub]
      change Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 0) -
        Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 1) = 1
      rw [show ordinaryRankThreeCrystal.hodgeFil 0 = ⊤ from rfl,
        finrank_top, Module.finrank_fin_fun, finrank_ordinaryFil_first]
    · rw [hodgeJump_eq_finrank_sub]
      change Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 1) -
        Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 2) = 1
      rw [finrank_ordinaryFil_first, finrank_ordinaryFil_second]
    · rw [hodgeJump_eq_finrank_sub]
      change Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 2) -
        Module.finrank ℚ ↥(ordinaryRankThreeCrystal.hodgeFil 3) = 1
      rw [finrank_ordinaryFil_second, show ordinaryRankThreeCrystal.hodgeFil 3 = ⊥ from rfl,
        finrank_bot]
private theorem ordinaryFil_coord_mem (k : ℤ) {x : Fin 3 → ℚ}
  (hx : x ∈ ordinaryRankThreeCrystal.hodgeFil k) (j : Fin 3) :
  x j • (Pi.single j 1 : Fin 3 → ℚ) ∈ ordinaryRankThreeCrystal.hodgeFil k := by
  dsimp only [ordinaryRankThreeCrystal] at hx ⊢
  split_ifs at hx ⊢
  · exact Submodule.mem_top
  · change (x j • (Pi.single j 1 : Fin 3 → ℚ)) 0 = 0
    have hxZero : x 0 = 0 := hx
    fin_cases j
    all_goals simp [hxZero]
  · refine ⟨?_, ?_⟩
    · change (x j • (Pi.single j 1 : Fin 3 → ℚ)) 0 = 0
      have hxZero : x 0 = 0 := hx.1
      fin_cases j
      all_goals simp [hxZero]
    · change (x j • (Pi.single j 1 : Fin 3 → ℚ)) 1 = 0
      have hxOne : x 1 = 0 := hx.2
      fin_cases j
      all_goals simp [hxOne]
  · rw [(Submodule.mem_bot ℚ).mp hx]
    simp
/-- `(ordinaryZeroLine, ordinaryUpperPlane)` splits the Hodge filtration of
`ordinaryRankThreeCrystal`. -/
theorem isSplitting_ordinaryRankThree :
  IsFiltrationSplitting ordinaryRankThreeCrystal ordinaryZeroLine ordinaryUpperPlane := by
  have hdisj : Disjoint ordinaryZeroLine ordinaryUpperPlane := by
    rw [Submodule.disjoint_def]
    intro x hxZ hxU
    rcases Submodule.mem_span_singleton.mp hxZ with ⟨c, rfl⟩
    have h0 : (c • (Pi.single 0 1 : Fin 3 → ℚ)) 0 = 0 := hxU
    simp [show c = 0 by simpa using h0]
  have hcodisj : Codisjoint ordinaryZeroLine ordinaryUpperPlane := by
    rw [codisjoint_iff_le_sup]
    intro x _
    have hxSplit : x = x 0 • (Pi.single 0 1 : Fin 3 → ℚ) + ![0, x 1, x 2] := by
      ext i
      fin_cases i
      all_goals simp
    rw [hxSplit]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) rfl
  refine ⟨⟨hdisj, hcodisj⟩, fun h ↦ le_antisymm (sup_le inf_le_right inf_le_right) fun x hx ↦ ?_⟩
  let u : Fin 3 → ℚ := x 0 • (Pi.single 0 1 : Fin 3 → ℚ)
  have hleft : u ∈ ordinaryZeroLine ⊓ ordinaryRankThreeCrystal.hodgeFil h :=
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ordinaryFil_coord_mem h hx 0⟩
  have hright : x - u ∈ ordinaryUpperPlane ⊓ ordinaryRankThreeCrystal.hodgeFil h :=
    ⟨by change (x - u) 0 = 0
        simp [u], (ordinaryRankThreeCrystal.hodgeFil h).sub_mem hx hleft.2⟩
  rw [show x = u + (x - u) by abel]
  exact Submodule.add_mem_sup hleft hright
private theorem coord_proj_mem_of_stable_ordinary
  {W : Submodule ℚ (Fin 3 → ℚ)} (hW : IsPhiStable ordinaryRankThreeCrystal W)
  {w : Fin 3 → ℚ} (hw : w ∈ W) (j : Fin 3) : w j • (Pi.single j 1 : Fin 3 → ℚ) ∈ W := by
  let wOne := ordinaryRankThreeCrystal.phiLinear w
  let wTwo := ordinaryRankThreeCrystal.phiLinear wOne
  let c : Fin 3 → ℚ × ℚ × ℚ := ![(1 / 14976, -650 / 14976, 15625 / 14976),
    (-1 / 14400, 626 / 14400, -625 / 14400), (1 / 374400, -26 / 374400, 25 / 374400)]
  have hEq : w j • (Pi.single j 1 : Fin 3 → ℚ) =
    (c j).1 • wTwo + (c j).2.1 • wOne + (c j).2.2 • w := by
    ext i
    fin_cases j
    all_goals
      fin_cases i
      all_goals
        dsimp only [c, wTwo, wOne, ordinaryRankThreeCrystal, Matrix.toLin'_apply,
          Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
        rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
        norm_num
        ring
  rw [hEq]
  exact W.add_mem (W.add_mem (W.smul_mem _ (hW wOne (hW w hw))) (W.smul_mem _ (hW w hw)))
    (W.smul_mem _ hw)
private theorem hodgeEndpoint_ordinary_expand (L : Submodule ℚ (Fin 3 → ℚ)) :
  hodgeEndpoint ordinaryRankThreeCrystal L =
  ((Module.finrank ℚ ↥(L ⊓ ordinaryRankThreeCrystal.hodgeFil 1) -
    Module.finrank ℚ ↥(L ⊓ ordinaryRankThreeCrystal.hodgeFil 2) : ℕ) : ℤ) +
  2 * ((Module.finrank ℚ ↥(L ⊓ ordinaryRankThreeCrystal.hodgeFil 2) : ℕ) : ℤ) := by
  unfold hodgeEndpoint
  change ∑ h ∈ Finset.Ico (0 : ℤ) 3, h * (subspaceHodgeJump ordinaryRankThreeCrystal L h : ℤ) = _
  rw [show Finset.Ico (0 : ℤ) 3 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [subspaceHodgeJump]
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
    show ordinaryRankThreeCrystal.hodgeFil 3 = ⊥ from rfl, inf_bot_eq, finrank_bot, tsub_zero]
  ring
private theorem endpoints_eq_on_coordLine (j : Fin 3)
  (U : Submodule ℚ (Fin 3 → ℚ)) (hU : IsPhiStable ordinaryRankThreeCrystal U)
  (hle : U ≤ ordinaryCoordLine j) : newtonEndpoint ordinaryRankThreeCrystal U hU =
  (hodgeEndpoint ordinaryRankThreeCrystal U : ℚ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ej : Fin 3 → ℚ := Pi.single j 1
  have hvNe : ej ≠ 0 := fun h ↦ by
    have hj : ej j = 0 := congr_fun h j
    simp [ej] at hj
  have hspanDim : Module.finrank ℚ ↥(ordinaryCoordLine j) = 1 := finrank_span_singleton hvNe
  have hdimU : Module.finrank ℚ ↥U ≤ 1 := hspanDim ▸ Submodule.finrank_mono hle
  rcases (by omega : Module.finrank ℚ ↥U = 0 ∨ Module.finrank ℚ ↥U = 1) with h0 | h1
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [newtonEndpoint_congr _ hbot hU (isPhiStable_bot _), hbot]
    simp
  · have hself : U = ordinaryCoordLine j :=
      Submodule.eq_of_le_of_finrank_eq hle (h1.trans hspanDim.symm)
    have heig : ordinaryRankThreeCrystal.phiLinear ej = (![(1 : ℚ), 25, 625] j) • ej := by
      simpa [ej, Pi.basisFun_apply] using hasSatakeEigenbasis_ordinary j
    have hdiagNe : ![(1 : ℚ), 25, 625] j ≠ 0 := by
      fin_cases j
      all_goals norm_num
    have hN : newtonEndpoint ordinaryRankThreeCrystal (ordinaryCoordLine j)
      (isPhiStable_span_singleton heig) =
      (padicValRat ordinaryRankThreeCrystal.primeBase (![(1 : ℚ), 25, 625] j) : ℚ) /
      (ordinaryRankThreeCrystal.inertiaDeg : ℚ) :=
      (newtonEndpoint_span_singleton ordinaryRankThreeCrystal hvNe hdiagNe heig).2
    rw [newtonEndpoint_congr _ hself hU (isPhiStable_span_singleton heig), hself, hN]
    fin_cases j
    · change (padicValRat 5 1 : ℚ) / 2 =
        (hodgeEndpoint ordinaryRankThreeCrystal (ordinaryCoordLine 0) : ℚ)
      have hf1 : ordinaryCoordLine 0 ⊓ ordinaryRankThreeCrystal.hodgeFil 1 = ⊥ :=
        isSplitting_ordinaryRankThree.1.disjoint.eq_bot
      have hf2 : ordinaryCoordLine 0 ⊓ ordinaryRankThreeCrystal.hodgeFil 2 = ⊥ :=
        eq_bot_iff.mpr (le_trans (inf_le_inf_left _
        (inf_le_left : ordinaryRankThreeCrystal.hodgeFil 2 ≤ _)) (le_of_eq hf1))
      rw [hodgeEndpoint_ordinary_expand, hf1, hf2, finrank_bot, padicValRat.one]
      norm_num
    · change (padicValRat 5 25 : ℚ) / 2 =
        (hodgeEndpoint ordinaryRankThreeCrystal (ordinaryCoordLine 1) : ℚ)
      have hdim1 : Module.finrank ℚ ↥(ordinaryCoordLine 1) = 1 := hspanDim
      have hle1 : ordinaryCoordLine 1 ≤ ordinaryRankThreeCrystal.hodgeFil 1 := by
        rw [ordinaryCoordLine, Submodule.span_singleton_le_iff_mem]
        change (Pi.single 1 1 : Fin 3 → ℚ) 0 = 0
        simp
      have hf2 : ordinaryCoordLine 1 ⊓ ordinaryRankThreeCrystal.hodgeFil 2 = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxL, hxF⟩
        rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
        have h1' : (c • (Pi.single 1 1 : Fin 3 → ℚ)) 1 = 0 := hxF.2
        simp [show c = 0 by simpa using h1']
      rw [hodgeEndpoint_ordinary_expand, inf_eq_left.mpr hle1, hf2, hdim1, finrank_bot,
        show (25 : ℚ) = ((5 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow,
        padicValRat.self (by decide)]
      norm_num
    · change (padicValRat 5 625 : ℚ) / 2 =
        (hodgeEndpoint ordinaryRankThreeCrystal (ordinaryCoordLine 2) : ℚ)
      have hdim2 : Module.finrank ℚ ↥(ordinaryCoordLine 2) = 1 := hspanDim
      have hle2 : ordinaryCoordLine 2 ≤ ordinaryRankThreeCrystal.hodgeFil 2 := by
        rw [ordinaryCoordLine, Submodule.span_singleton_le_iff_mem]
        refine ⟨?_, ?_⟩
        · change (Pi.single 2 1 : Fin 3 → ℚ) 0 = 0
          simp
        · change (Pi.single 2 1 : Fin 3 → ℚ) 1 = 0
          simp
      have hle1 : ordinaryCoordLine 2 ≤ ordinaryRankThreeCrystal.hodgeFil 1 :=
        le_trans hle2 inf_le_left
      rw [hodgeEndpoint_ordinary_expand, inf_eq_left.mpr hle1, inf_eq_left.mpr hle2, hdim2,
        show (625 : ℚ) = ((5 : ℕ) : ℚ) ^ 4 by norm_num, padicValRat.pow,
        padicValRat.self (by decide)]
      norm_num
private theorem ordinaryFil_sup_distrib {j : Fin 3} {A B : Submodule ℚ (Fin 3 → ℚ)}
  (hA : A ≤ ordinaryCoordLine j) (hB : ∀ v ∈ B, v j = 0) (k : ℤ) :
  (A ⊓ ordinaryRankThreeCrystal.hodgeFil k) ⊔ (B ⊓ ordinaryRankThreeCrystal.hodgeFil k) =
  (A ⊔ B) ⊓ ordinaryRankThreeCrystal.hodgeFil k := by
  apply le_antisymm (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  intro x ⟨hxSup, hxFil⟩
  rcases Submodule.mem_sup.mp hxSup with ⟨a, ha, b, hb, rfl⟩
  rcases Submodule.mem_span_singleton.mp (hA ha) with ⟨c, rfl⟩
  have hcEq : (c • (Pi.single j 1 : Fin 3 → ℚ) + b) j • (Pi.single j 1 : Fin 3 → ℚ) =
    c • (Pi.single j 1 : Fin 3 → ℚ) := by simp [hB b hb]
  have haFil : c • (Pi.single j 1 : Fin 3 → ℚ) ∈ ordinaryRankThreeCrystal.hodgeFil k :=
    hcEq ▸ ordinaryFil_coord_mem k hxFil j
  have hbFil : b ∈ ordinaryRankThreeCrystal.hodgeFil k := by
    simpa using (ordinaryRankThreeCrystal.hodgeFil k).sub_mem hxFil haFil
  exact Submodule.add_mem_sup ⟨ha, haFil⟩ ⟨hb, hbFil⟩
private theorem endpoints_eq_on_ordinary_subspace
  (W : Submodule ℚ (Fin 3 → ℚ)) (hW : IsPhiStable ordinaryRankThreeCrystal W) :
  newtonEndpoint ordinaryRankThreeCrystal W hW =
  (hodgeEndpoint ordinaryRankThreeCrystal W : ℚ) := by
  have hF := isFilteredCrystal_ordinary
  let U : Fin 3 → Submodule ℚ (Fin 3 → ℚ) := fun j ↦ W ⊓ ordinaryCoordLine j
  have hU : ∀ j : Fin 3, IsPhiStable ordinaryRankThreeCrystal (U j) := fun j ↦
    isPhiStable_inf hW (isPhiStable_span_singleton (by
      simpa [Pi.basisFun_apply] using hasSatakeEigenbasis_ordinary j))
  have hWeq : U 0 ⊔ (U 1 ⊔ U 2) = W := by
    refine le_antisymm (sup_le inf_le_left (sup_le inf_le_left inf_le_left)) fun w hw ↦ ?_
    have hwSplit : w = w 0 • (Pi.single 0 1 : Fin 3 → ℚ) +
      (w 1 • (Pi.single 1 1 : Fin 3 → ℚ) + w 2 • (Pi.single 2 1 : Fin 3 → ℚ)) := by
      ext i
      fin_cases i
      all_goals simp
    rw [hwSplit]
    exact Submodule.add_mem_sup ⟨coord_proj_mem_of_stable_ordinary hW hw 0,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩ (Submodule.add_mem_sup
      ⟨coord_proj_mem_of_stable_ordinary hW hw 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
      ⟨coord_proj_mem_of_stable_ordinary hW hw 2,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  have hdisj12 : Disjoint (U 1) (U 2) := Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ by
    rcases Submodule.mem_span_singleton.mp hx1.2 with ⟨c1, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx2.2 with ⟨c2, h2⟩
    simp [show c1 = 0 by simpa using (congr_fun h2 1).symm]
  have hsubUpper : U 1 ⊔ U 2 ≤ ordinaryUpperPlane := sup_le
    (le_trans inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr (by
      change (Pi.single 1 1 : Fin 3 → ℚ) 0 = 0
      simp)))
    (le_trans inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr (by
      change (Pi.single 2 1 : Fin 3 → ℚ) 0 = 0
      simp)))
  have hdisj0 : Disjoint (U 0) (U 1 ⊔ U 2) :=
    Disjoint.mono inf_le_right hsubUpper isSplitting_ordinaryRankThree.1.disjoint
  have hdist12 := ordinaryFil_sup_distrib (A := U 1) (B := U 2) inf_le_right fun v hv ↦ by
    rcases Submodule.mem_span_singleton.mp hv.2 with ⟨c, rfl⟩
    simp
  have hdist0 := ordinaryFil_sup_distrib (A := U 0) (B := U 1 ⊔ U 2) inf_le_right
    fun v hv ↦ hsubUpper hv
  rw [← newtonEndpoint_congr _ hWeq (isPhiStable_sup (hU 0) (isPhiStable_sup (hU 1) (hU 2))) hW,
    newtonEndpoint_sup_of_disjoint _ hF.2.2.1 hdisj0 (hU 0) (isPhiStable_sup (hU 1) (hU 2)),
    newtonEndpoint_sup_of_disjoint _ hF.2.2.1 hdisj12 (hU 1) (hU 2),
    endpoints_eq_on_coordLine 0 (U 0) (hU 0) inf_le_right,
    endpoints_eq_on_coordLine 1 (U 1) (hU 1) inf_le_right,
    endpoints_eq_on_coordLine 2 (U 2) (hU 2) inf_le_right,
    ← hWeq, hodgeEndpoint_sup_of_distrib hF hdisj0 hdist0,
    hodgeEndpoint_sup_of_distrib hF hdisj12 hdist12]
  push_cast
  rfl
/-- Closed weak-admissibility certification for `ordinaryRankThreeCrystal`. -/
theorem isWeaklyAdmissible_ordinary : IsWeaklyAdmissible ordinaryRankThreeCrystal := by
  refine ⟨isFilteredCrystal_ordinary, ?_,
    endpoints_eq_on_ordinary_subspace ⊤ (isPhiStable_top _), fun W hW ↦
      le_of_eq (endpoints_eq_on_ordinary_subspace W hW).symm⟩
  rw [Module.finrank_fin_fun]
  decide
/-- Closed weak-admissibility certification for `ordinaryUpperSubCrystal`. -/
theorem isWeaklyAdmissible_ordinaryUpperSub : IsWeaklyAdmissible ordinaryUpperSubCrystal := by
  apply isWeaklyAdmissible_subCrystal isWeaklyAdmissible_ordinary
    ordinaryUpperPlane isPhiStable_ordinaryUpperPlane
  · rw [show ordinaryUpperPlane = ordinaryRankThreeCrystal.hodgeFil 1 from rfl,
      finrank_ordinaryFil_first]
  · exact endpoints_eq_on_ordinary_subspace ordinaryUpperPlane isPhiStable_ordinaryUpperPlane
/-- Sharpness counterexample crystal on `Fin 2 → ℚ` (`p = 3`, `f = 1`) with `diag(9, 1/3)`. -/
noncomputable def inadmissibleSlopeCrystal : FilteredPhiCrystal ℚ (Fin 2 → ℚ) :=
  { primeBase := 3, inertiaDeg := 1, phiLinear := Matrix.toLin' (Matrix.diagonal ![(9 : ℚ), 1 / 3]),
    hodgeFil := supersingularRankTwoCrystal.hodgeFil, filLow := 0, filHigh := 2 }
/-- Scoped primality instance `Nat.Prime 3` for `inadmissibleSlopeCrystal`. -/
scoped instance instPrimeInadmissible :
  Fact (Nat.Prime inadmissibleSlopeCrystal.primeBase) := ⟨by decide⟩
private theorem det_inadmissible_eq : LinearMap.det inadmissibleSlopeCrystal.phiLinear = 3 := by
  dsimp only [inadmissibleSlopeCrystal]
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num
private theorem isFilteredCrystal_inadmissible : IsFilteredCrystal inadmissibleSlopeCrystal :=
  ⟨by decide, by decide, det_inadmissible_eq ▸ by norm_num, isFilteredCrystal_supersingular.2.2.2⟩
/-- Destabilizing `φ`-stable eigenline `ℚ · (0, 1)` of slope `-1` in `inadmissibleSlopeCrystal`. -/
def inadmissibleLine : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![(0 : ℚ), 1]}
/-- `inadmissibleLine` violates the Colmez--Fontaine polygon inequality (`t_N < t_H`). -/
theorem inadmissibleLine_slope_violation :
  ∃ hLine : IsPhiStable inadmissibleSlopeCrystal inadmissibleLine,
  newtonEndpoint inadmissibleSlopeCrystal inadmissibleLine hLine <
  (hodgeEndpoint inadmissibleSlopeCrystal inadmissibleLine : ℚ) := by
  have heig : inadmissibleSlopeCrystal.phiLinear ![(0 : ℚ), 1] =
    (1 / 3 : ℚ) • ![(0 : ℚ), 1] := by
    ext i
    fin_cases i
    all_goals
      dsimp only [inadmissibleSlopeCrystal]
      simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hvNe : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ by simpa using congr_fun h 1
  have hStable : IsPhiStable inadmissibleSlopeCrystal inadmissibleLine :=
    isPhiStable_span_singleton heig
  refine ⟨hStable, ?_⟩
  have hN : newtonEndpoint inadmissibleSlopeCrystal inadmissibleLine hStable =
    (padicValRat inadmissibleSlopeCrystal.primeBase (1 / 3) : ℚ) /
    (inadmissibleSlopeCrystal.inertiaDeg : ℚ) :=
    (newtonEndpoint_span_singleton inadmissibleSlopeCrystal hvNe (by norm_num) heig).2
  rw [hN]
  have hval : padicValRat inadmissibleSlopeCrystal.primeBase (1 / 3) = -1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    change padicValRat 3 (1 / 3) = -1
    rw [show (1 / 3 : ℚ) = (((3 : ℕ) : ℚ))⁻¹ by norm_num, padicValRat.inv,
      padicValRat.self (by decide)]
  have hhodgeCast : (0 : ℚ) ≤ (hodgeEndpoint inadmissibleSlopeCrystal inadmissibleLine : ℚ) := by
    exact_mod_cast (by simpa [inadmissibleSlopeCrystal] using
      filLow_mul_finrank_le_hodgeEndpoint isFilteredCrystal_inadmissible inadmissibleLine)
  rw [hval, show inadmissibleSlopeCrystal.inertiaDeg = 1 from rfl]
  linarith
/-- Sharpness theorem: `inadmissibleSlopeCrystal` satisfies `t_N(⊤) = t_H(⊤) = 1`, yet is NOT
`IsWeaklyAdmissible`. -/
theorem inadmissibleSlopeCrystal_sharpness : IsFilteredCrystal inadmissibleSlopeCrystal ∧
  newtonEndpoint inadmissibleSlopeCrystal ⊤ (isPhiStable_top inadmissibleSlopeCrystal) =
  (hodgeEndpoint inadmissibleSlopeCrystal ⊤ : ℚ) ∧
  ¬ IsWeaklyAdmissible inadmissibleSlopeCrystal := by
  have htopN : newtonEndpoint inadmissibleSlopeCrystal ⊤
    (isPhiStable_top inadmissibleSlopeCrystal) = 1 := by
    rw [newtonEndpoint_top, det_inadmissible_eq]
    change (padicValRat 3 (3 : ℚ) : ℚ) / 1 = 1
    rw [padicValRat_three_self]
    norm_num
  have htopH : hodgeEndpoint inadmissibleSlopeCrystal ⊤ = 1 :=
    show hodgeEndpoint supersingularRankTwoCrystal ⊤ = 1 by
      rw [hodgeEndpoint_top_of_regularWeights isFilteredCrystal_supersingular
        isRegularWeights_supersingular, Fin.sum_univ_two]
      rfl
  refine ⟨isFilteredCrystal_inadmissible, ?_, fun hWA ↦ ?_⟩
  · rw [htopN, htopH]
    norm_num
  · rcases inadmissibleLine_slope_violation with ⟨hLine, hlt⟩
    exact not_le_of_gt hlt (hWA.2.2.2 inadmissibleLine hLine)
end GroundProducers

end NumberTheory.GaloisRepresentations.AdmissiblePhiCrystal
