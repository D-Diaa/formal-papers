module

public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Submodularity
public import TauCeti.NumberTheory.Height.Twisted.Basic
public import TauCeti.NumberTheory.Height.Twisted.Weight.Global

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.ExteriorPower.LinearForms
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds
import TauCeti.NumberTheory.Height.Subspace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Evertse–Ferretti Subspace Weight Filtration and Twisted Subspace Determinants

Implements the supermodular subspace-weight filtration of Evertse–Ferretti (§15) on a number
field `K`, together with the twisted subspace determinant `twistedSubspaceDet` and its upper,
lower, and quotient bounds.

## Main declarations

- `NumberField.dotForm`, `NumberField.dotForms`: conversion from coefficient vectors to dual forms.
- `NumberField.weightGap`: the supermodular objective `w(W) log Q - h(W)`.
- `NumberField.maxWeightSubspace`: the unique largest maximizer `U_Q ⊊ K^n` of `weightGap`
  (or `⊥` when the maximum is `0`).
- `NumberField.exists_hyperplanes_covering_maxWeightSubspace`: covers `⋃_{Q > 1} U_Q` by at most
  `2 ^ (n * S.card)` nonzero `K`-rational hyperplanes, completely independently of `[K : ℚ]`.
- `NumberField.twistedSubspaceDet`: basis-independent twisted Plücker determinant of a subspace.
- `NumberField.twistedSubspaceDet_le_of_weight` and `NumberField.le_twistedSubspaceDet_of_weight`:
  upper and lower bounds connecting `twistedSubspaceDet` to `TauCeti.weight` and `subspaceHeight`.
- `NumberField.twistedSubspaceDet_le_mul_prod_twistedHeight`: Laplace-expansion quotient bound
  comparing `twistedSubspaceDet W` with `twistedSubspaceDet W₁ * ∏ j, twistedHeight (y j)`.
- `NumberField.subspaceLogHeight_ge_of_twistedSubspaceDet_le`: lower bound on `subspaceLogHeight W`
  from a small ratio `twistedSubspaceDet W / twistedSubspaceDet (W ⊓ maxWeightSubspace L c Q)`.
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-! ### Dual linear forms from coefficient vectors -/

section FieldOps

variable {K : Type*} [Field K] {n : ℕ}

/-- The dual linear form on `Fin n → K` taking dot product with `a`. -/
def dotForm (a : Fin n → K) : Module.Dual K (Fin n → K) where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a x y
  map_smul' r x := by simp [dotProduct_smul]

@[simp]
theorem dotForm_apply (a x : Fin n → K) : dotForm a x = a ⬝ᵥ x := by rfl

/-- Converting a family of coefficient vectors at every place into dual linear forms. -/
abbrev dotForms {Ω : Type*} (L : Ω → Fin n → Fin n → K) :
    Ω → Fin n → Module.Dual K (Fin n → K) :=
  fun v i ↦ dotForm (L v i)

theorem dotForm_injective : Function.Injective (dotForm (K := K) (n := n)) := by
  intro a b hab
  ext j
  have h := LinearMap.congr_fun hab (Pi.single j 1)
  simpa [dotForm_apply] using h

theorem linearIndependent_dotForms {l : Fin n → Fin n → K} (hl : LinearIndependent K l) :
    LinearIndependent K (fun i ↦ dotForm (l i)) := by
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g hg
  refine hl g ?_
  ext j
  have h := LinearMap.congr_fun hg (Pi.single j 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotForm_apply,
    dotProduct_single, mul_one, LinearMap.zero_apply] at h
  simpa [Finset.sum_apply] using h

theorem span_dotForms_eq_top {l : Fin n → Fin n → K} (hl : LinearIndependent K l) :
    Submodule.span K (Set.range (fun i ↦ dotForm (l i))) = ⊤ := by
  have hli := linearIndependent_dotForms hl
  exact hli.span_eq_top_of_card_eq_finrank' (by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun, Fintype.card_fin])

theorem hasFiniteSupport_of_out_eq_zero {Ω : Type*} {S : Finset Ω} {c : Ω → Fin n → ℝ}
    (hcout : ∀ v ∉ S, c v = 0) : Function.HasFiniteSupport c :=
  S.finite_toSet.subset fun v hv ↦ by
    by_contra hvS
    exact hv (hcout v hvS)

theorem weight_eq_sum_finset {Ω : Type*} {S : Finset Ω} (L : Ω → Fin n → Fin n → K)
    {c : Ω → Fin n → ℝ} (hcout : ∀ v ∉ S, c v = 0) (W : Submodule K (Fin n → K)) :
    TauCeti.weight (dotForms L) c W = ∑ v ∈ S, TauCeti.localWeight (dotForms L v) (c v) W :=
  TauCeti.weight_eq_sum_of_support_subset (dotForms L) c W fun v hv ↦ by
    by_contra hvS
    exact hv (hcout v hvS)

/-- Exact Cauchy–Binet expansion of `plucker (l ∘ x) s`. -/
theorem plucker_apply_forms_eq_sum {p : ℕ} (l : Fin n → Fin n → K) (x : Fin p → Fin n → K)
    (s : powersetCard (Fin n) p) :
    plucker (fun k i ↦ l i ⬝ᵥ x k) s =
      ∑ t : powersetCard (Fin n) p,
        plucker x t * plucker (fun a j ↦ l (ofFinEmbEquiv.symm s a) j) t := by
  rw [plucker_apply, ← det_mul_transpose_eq_sum_plucker_mul]
  congr 1
  ext k a
  simp [Matrix.mul_apply, dotProduct, mul_comm]

/-- A proper subspace `U ≠ ⊤` of `Fin n → K` is contained in the kernel of a nonzero dual form. -/
theorem exists_nonzero_dual_le_ker {U : Submodule K (Fin n → K)} (hU : U ≠ ⊤) :
    ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧ U ≤ LinearMap.ker φ := by
  have hnt : Nontrivial ((Fin n → K) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hU
  have hpos : 0 < Module.finrank K ((Fin n → K) ⧸ U) := Module.finrank_pos
  set b := Module.finBasis K ((Fin n → K) ⧸ U)
  let i0 : Fin (Module.finrank K ((Fin n → K) ⧸ U)) := ⟨0, hpos⟩
  let φ : Module.Dual K (Fin n → K) := (b.coord i0).comp U.mkQ
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective U (b i0)
    have hval := LinearMap.congr_fun h0 x
    simp only [φ, LinearMap.comp_apply, hx, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, LinearMap.zero_apply] at hval
    exact one_ne_zero hval
  · intro x hx
    simp [φ, (Submodule.Quotient.mk_eq_zero U).mpr hx]

end FieldOps

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-! ### Supermodular weight gap and Evertse–Ferretti filtration -/

/-- The Evertse–Ferretti weight-height gap `w(W) log Q - h(W)`. -/
def weightGap (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ)
    (W : Submodule K (Fin n → K)) : ℝ :=
  TauCeti.weight (dotForms L) c W * Real.log Q - W.subspaceLogHeight

@[simp]
theorem weightGap_bot (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ) :
    weightGap L c Q ⊥ = 0 := by
  simp [weightGap]

theorem weightGap_top {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) (hcsum : ∑ v ∈ S, ∑ i, c v i = 0) (Q : ℝ) :
    weightGap L c Q ⊤ = 0 := by
  have hsupp : Function.support (fun v ↦ ∑ i, c v i) ⊆ (S : Set (Place K)) := by
    intro v hv
    by_contra hvS
    exact hv (by simp [hcout v hvS])
  have hli : ∀ v, LinearIndependent K (dotForms L v) :=
    fun v ↦ linearIndependent_dotForms (hL v)
  have hsp : ∀ v, Submodule.span K (Set.range (dotForms L v)) = ⊤ :=
    fun v ↦ span_dotForms_eq_top (hL v)
  have hwt : TauCeti.weight (dotForms L) c ⊤ = 0 := by
    rw [TauCeti.weight_top hli hsp, finsum_eq_sum_of_support_subset _ hsupp, hcsum]
  simp [weightGap, hwt]

omit [NumberField K] in
theorem weight_le_sum_abs {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) (W : Submodule K (Fin n → K)) :
    TauCeti.weight (dotForms L) c W ≤ ∑ v ∈ S, ∑ i : Fin n, |c v i| := by
  rw [weight_eq_sum_finset L hcout W]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  obtain ⟨s, _, hs⟩ := TauCeti.exists_localWeight_eq_sum
    (TauCeti.localWeightBases_nonempty (span_dotForms_eq_top (hL v)) W) (c v)
  change TauCeti.localWeight (fun i ↦ dotForm (L v i)) (c v) W ≤ _
  rw [hs]
  calc ∑ i ∈ s, c v i ≤ ∑ i ∈ s, |c v i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ ≤ ∑ i : Fin n, |c v i| :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg _

/-- Supermodularity of `weightGap` for `Q ≥ 1`. -/
theorem weightGap_inf_add_weightGap_sup {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 1 ≤ Q)
    (U W : Submodule K (Fin n → K)) :
    weightGap L c Q U + weightGap L c Q W ≤
      weightGap L c Q (U ⊓ W) + weightGap L c Q (U ⊔ W) := by
  have hw : TauCeti.weight (dotForms L) c U + TauCeti.weight (dotForms L) c W ≤
      TauCeti.weight (dotForms L) c (U ⊓ W) + TauCeti.weight (dotForms L) c (U ⊔ W) :=
    TauCeti.weight_inf_add_weight_sup (L := dotForms L) (fun v ↦ span_dotForms_eq_top (hL v))
      (hasFiniteSupport_of_out_eq_zero hcout) U W
  have hh := Submodule.subspaceLogHeight_inf_add_sup_le U W
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hmul := mul_le_mul_of_nonneg_right hw hlog
  dsimp only [weightGap]
  linarith

/-- The finite set of subspaces where `weightGap` is nonnegative. -/
theorem finite_weightGap_nonneg {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 1 ≤ Q) :
    {W : Submodule K (Fin n → K) | 0 ≤ weightGap L c Q W}.Finite := by
  set B := (∑ v ∈ S, ∑ i : Fin n, |c v i|) * Real.log Q
  refine (Northcott.finite_le (h := Submodule.subspaceLogHeight (ι := Fin n) (K := K)) B).subset ?_
  intro W hW
  have hw := weight_le_sum_abs hL hcout W
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h1 : TauCeti.weight (dotForms L) c W * Real.log Q ≤ B :=
    mul_le_mul_of_nonneg_right hw hlog
  have hW' : 0 ≤ TauCeti.weight (dotForms L) c W * Real.log Q - W.subspaceLogHeight := hW
  change W.subspaceLogHeight ≤ B
  linarith

/-- The set of maximizers of `weightGap L c Q` is nonempty and finite for `Q ≥ 1`. -/
theorem exists_max_weightGap {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ W, weightGap L c Q W ≤ M) ∧
      ∃ W, weightGap L c Q W = M := by
  classical
  have hfin := finite_weightGap_nonneg hL hcout hQ
  have hne : hfin.toFinset.Nonempty := ⟨⊥, hfin.mem_toFinset.mpr (by simp)⟩
  obtain ⟨U, hUmem, hUmax⟩ := hfin.toFinset.exists_max_image (weightGap L c Q) hne
  refine ⟨weightGap L c Q U, hfin.mem_toFinset.mp hUmem, fun W ↦ ?_, U, rfl⟩
  by_cases hW : 0 ≤ weightGap L c Q W
  · exact hUmax W (hfin.mem_toFinset.mpr hW)
  · exact (le_of_not_ge hW).trans (hfin.mem_toFinset.mp hUmem)

/-- The unique largest maximizer of `weightGap L c Q` when its maximum is strictly positive,
and `⊥` otherwise. -/
def maxWeightSubspace (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ) :
    Submodule K (Fin n → K) :=
  sSup {W : Submodule K (Fin n → K) | 0 < weightGap L c Q W ∧
    ∀ U : Submodule K (Fin n → K), weightGap L c Q U ≤ weightGap L c Q W}

/-- Auxiliary: the supremum of a nonempty finite set of maximizers of a supermodular function is
itself a maximizer. -/
private theorem sup_mem_maximizers {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 1 ≤ Q) {M : ℝ}
    (hmax : ∀ U, weightGap L c Q U ≤ M)
    {A : Finset (Submodule K (Fin n → K))} (hAne : A.Nonempty)
    (hA : ∀ W ∈ A, weightGap L c Q W = M) :
    weightGap L c Q (A.sup id) = M := by
  classical
  induction hAne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hA a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    have ha : weightGap L c Q a = M := hA a (Finset.mem_cons_self a s)
    have hsM : weightGap L c Q (s.sup id) = M :=
      ih fun W hW ↦ hA W (Finset.mem_cons_of_mem hW)
    rw [Finset.sup_cons, id_eq]
    have hsup := weightGap_inf_add_weightGap_sup hL hcout hQ a (s.sup id)
    have hinf := hmax (a ⊓ s.sup id)
    have htop := hmax (a ⊔ s.sup id)
    linarith

theorem maxWeightSubspace_eq_bot_or_isMax {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 1 ≤ Q) :
    (maxWeightSubspace L c Q = ⊥ ∧ ∀ W, weightGap L c Q W ≤ 0) ∨
      (0 < weightGap L c Q (maxWeightSubspace L c Q) ∧
        (∀ W, weightGap L c Q W ≤ weightGap L c Q (maxWeightSubspace L c Q)) ∧
        ∀ W, weightGap L c Q W = weightGap L c Q (maxWeightSubspace L c Q) →
          W ≤ maxWeightSubspace L c Q) := by
  classical
  set T : Set (Submodule K (Fin n → K)) :=
    {W | 0 < weightGap L c Q W ∧ ∀ U, weightGap L c Q U ≤ weightGap L c Q W}
  have hTsub : T ⊆ {W | 0 ≤ weightGap L c Q W} := fun W hW ↦ hW.1.le
  have hTfin : T.Finite := (finite_weightGap_nonneg hL hcout hQ).subset hTsub
  obtain ⟨M, hM0, hMmax, W₀, hW₀⟩ := exists_max_weightGap hL hcout hQ
  rcases hM0.eq_or_lt with rfl | hMpos
  · left
    have hTempty : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦
      not_lt_of_ge (hMmax W) hW.1
    exact ⟨by simp [maxWeightSubspace, T, hTempty], hMmax⟩
  · right
    have hW₀mem : W₀ ∈ T := ⟨hW₀.symm ▸ hMpos, fun U ↦ hW₀.symm ▸ hMmax U⟩
    have hAne : hTfin.toFinset.Nonempty := ⟨W₀, hTfin.mem_toFinset.mpr hW₀mem⟩
    have hAeq : ∀ W ∈ hTfin.toFinset, weightGap L c Q W = M := fun W hW ↦ by
      have hWT := hTfin.mem_toFinset.mp hW
      exact le_antisymm (hMmax W) (hW₀ ▸ hWT.2 W₀)
    have hsup_eq : maxWeightSubspace L c Q = hTfin.toFinset.sup id := by
      rw [Finset.sup_id_eq_sSup, hTfin.coe_toFinset]
      rfl
    have hval : weightGap L c Q (maxWeightSubspace L c Q) = M := by
      rw [hsup_eq]
      exact sup_mem_maximizers hL hcout hQ hMmax hAne hAeq
    refine ⟨hval.symm ▸ hMpos, fun W ↦ hval.symm ▸ hMmax W, fun W hW ↦ ?_⟩
    have hWT : W ∈ T := ⟨hW.symm ▸ hval.symm ▸ hMpos, fun U ↦ hW.symm ▸ hval.symm ▸ hMmax U⟩
    exact le_sSup hWT

theorem maxWeightSubspace_ne_top {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hn : 1 ≤ n) (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) (hcsum : ∑ v ∈ S, ∑ i, c v i = 0)
    {Q : ℝ} (hQ : 1 ≤ Q) :
    maxWeightSubspace L c Q ≠ ⊤ := by
  rcases maxWeightSubspace_eq_bot_or_isMax hL hcout hQ with ⟨hbot, _⟩ | ⟨hpos, _, _⟩
  · rw [hbot]
    intro h
    have h1 : Module.finrank K (⊥ : Submodule K (Fin n → K)) =
        Module.finrank K (⊤ : Submodule K (Fin n → K)) :=
      congrArg (fun (U : Submodule K (Fin n → K)) ↦ Module.finrank K U) h
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at h1
    omega
  · intro h
    rw [h, weightGap_top hL hcout hcsum Q] at hpos
    exact lt_irrefl _ hpos

/-- For EVERY subspace `W` and EVERY `Q ≥ 1`, replacing `W` by `W ⊓ maxWeightSubspace L c Q`
cannot decrease `weightGap L c Q`. -/
theorem weightGap_le_weightGap_inf_maxWeightSubspace {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 1 ≤ Q) (W : Submodule K (Fin n → K)) :
    weightGap L c Q W ≤ weightGap L c Q (W ⊓ maxWeightSubspace L c Q) := by
  rcases maxWeightSubspace_eq_bot_or_isMax hL hcout hQ with ⟨hbot, hle0⟩ | ⟨_, hmax, _⟩
  · rw [hbot, inf_bot_eq, weightGap_bot]
    exact hle0 W
  · have hsup := weightGap_inf_add_weightGap_sup hL hcout hQ W (maxWeightSubspace L c Q)
    have htop := hmax (W ⊔ maxWeightSubspace L c Q)
    linarith

/-- On all nonzero `maxWeightSubspace L c Q` (`Q > 1`), the global weight `TauCeti.weight` is
injective. -/
theorem maxWeightSubspace_eq_of_weight_eq {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hcout : ∀ v ∉ S, c v = 0)
    {Q₁ Q₂ : ℝ} (hQ₁ : 1 < Q₁) (hQ₂ : 1 < Q₂)
    (hne₁ : maxWeightSubspace L c Q₁ ≠ ⊥) (hne₂ : maxWeightSubspace L c Q₂ ≠ ⊥)
    (hwt : TauCeti.weight (dotForms L) c (maxWeightSubspace L c Q₁) =
      TauCeti.weight (dotForms L) c (maxWeightSubspace L c Q₂)) :
    maxWeightSubspace L c Q₁ = maxWeightSubspace L c Q₂ := by
  set U₁ := maxWeightSubspace L c Q₁
  set U₂ := maxWeightSubspace L c Q₂
  have h1 := (maxWeightSubspace_eq_bot_or_isMax hL hcout hQ₁.le).resolve_left (fun h ↦ hne₁ h.1)
  have h2 := (maxWeightSubspace_eq_bot_or_isMax hL hcout hQ₂.le).resolve_left (fun h ↦ hne₂ h.1)
  have h12 : weightGap L c Q₁ U₂ ≤ weightGap L c Q₁ U₁ := h1.2.1 U₂
  have h21 : weightGap L c Q₂ U₁ ≤ weightGap L c Q₂ U₂ := h2.2.1 U₁
  dsimp only [weightGap] at h12 h21
  rw [hwt] at h12 h21
  have hh : U₁.subspaceLogHeight = U₂.subspaceLogHeight := by linarith
  have heq₁ : weightGap L c Q₁ U₂ = weightGap L c Q₁ U₁ := by
    simp only [weightGap, hwt, hh]
  have heq₂ : weightGap L c Q₂ U₁ = weightGap L c Q₂ U₂ := by
    simp only [weightGap, hwt, hh]
  exact le_antisymm (h2.2.2 U₁ heq₂) (h1.2.2 U₂ heq₁)

omit [NumberField K] in
/-- The cardinality of the range of `TauCeti.weight (dotForms L) c` is at most
`2 ^ (n * S.card)`. -/
theorem ncard_range_weight_le {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) :
    ∃ T : Finset ℝ, T.card ≤ 2 ^ (n * S.card) ∧
      ∀ W : Submodule K (Fin n → K), TauCeti.weight (dotForms L) c W ∈ T := by
  classical
  let f : (S → Finset (Fin n)) → ℝ := fun g ↦ ∑ v : S, ∑ i ∈ g v, c v.1 i
  refine ⟨Finset.univ.image f, ?_, fun W ↦ ?_⟩
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (S → Finset (Fin n))).card :=
          Finset.card_image_le
      _ = Fintype.card (S → Finset (Fin n)) := Finset.card_univ
      _ = (2 ^ n) ^ S.card := by simp [Fintype.card_finset]
      _ = 2 ^ (n * S.card) := by rw [← pow_mul]
  · choose s hs using fun v : S ↦
      TauCeti.exists_localWeight_eq_sum
        (TauCeti.localWeightBases_nonempty (span_dotForms_eq_top (hL v.1)) W) (c v.1)
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
    rw [weight_eq_sum_finset L hcout W, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun v _ ↦ (hs v).2.symm

/-- **Evertse–Ferretti §15 Exceptional Hyperplane Covering**: for any system `(L, c)` supported on
`S` with `∑ c = 0`, there exist at most `2 ^ (n * S.card)` nonzero `K`-rational hyperplanes
covering `maxWeightSubspace L c Q` simultaneously for ALL `Q > 1`. -/
theorem exists_hyperplanes_covering_maxWeightSubspace {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hn : 1 ≤ n) (hL : ∀ v, LinearIndependent K (L v))
    (hcout : ∀ v ∉ S, c v = 0) (hcsum : ∑ v ∈ S, ∑ i, c v i = 0) :
    ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
      ℋ.card ≤ 2 ^ (n * S.card) ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ Q : ℝ, 1 < Q → ∀ x ∈ maxWeightSubspace L c Q, x ≠ 0 → ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  obtain ⟨T, hTcard, hTmem⟩ := ncard_range_weight_le hL hcout
  let P : ℝ → Prop := fun t ↦ ∃ Q : ℝ, 1 < Q ∧ maxWeightSubspace L c Q ≠ ⊥ ∧
    TauCeti.weight (dotForms L) c (maxWeightSubspace L c Q) = t
  let T' := T.filter P
  have hchoose : ∀ t : T', ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧
      ∀ Q : ℝ, 1 < Q → maxWeightSubspace L c Q ≠ ⊥ →
        TauCeti.weight (dotForms L) c (maxWeightSubspace L c Q) = t.1 →
        maxWeightSubspace L c Q ≤ LinearMap.ker φ := by
    rintro ⟨t, ht⟩
    obtain ⟨Q₀, hQ₀, hne₀, hwt₀⟩ := (Finset.mem_filter.mp ht).2
    have hnetop : maxWeightSubspace L c Q₀ ≠ ⊤ :=
      maxWeightSubspace_ne_top hn hL hcout hcsum hQ₀.le
    obtain ⟨φ, hφne, hφker⟩ := exists_nonzero_dual_le_ker hnetop
    refine ⟨φ, hφne, fun Q hQ hne hwt ↦ ?_⟩
    have heq := maxWeightSubspace_eq_of_weight_eq hL hcout hQ hQ₀ hne hne₀ (hwt.trans hwt₀.symm)
    rwa [heq]
  choose φ hφne hφker using hchoose
  let ℋ := T'.attach.image φ
  refine ⟨ℋ, ?_, ?_, fun Q hQ x hx hx0 ↦ ?_⟩
  · calc ℋ.card ≤ T'.attach.card := Finset.card_image_le
      _ = T'.card := Finset.card_attach
      _ ≤ T.card := Finset.card_filter_le T P
      _ ≤ 2 ^ (n * S.card) := hTcard
  · intro ψ hψ
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hψ
    exact hφne t
  · have hne : maxWeightSubspace L c Q ≠ ⊥ := fun hbot ↦ hx0 (by simpa [hbot] using hx)
    set t := TauCeti.weight (dotForms L) c (maxWeightSubspace L c Q)
    have ht : t ∈ T' := Finset.mem_filter.mpr ⟨hTmem _, ⟨Q, hQ, hne, rfl⟩⟩
    refine ⟨φ ⟨t, ht⟩, Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact hφker ⟨t, ht⟩ Q hQ hne rfl hx

/-! ### Twisted subspace determinants and local/global bounds -/

/-- Local twisted Plücker factor of a tuple `x : Fin p → Fin n → K` at place `v`. -/
def localTwistedSubspaceDet {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (v : Place K) (x : Fin p → Fin n → K) : ℝ :=
  ⨆ s : powersetCard (Fin n) p,
    normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s) * Q ^ (-∑ i ∈ s.1, c v i)

/-- Unfolding lemma for `localTwistedSubspaceDet`. -/
theorem localTwistedSubspaceDet_def {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (v : Place K) (x : Fin p → Fin n → K) :
    localTwistedSubspaceDet L c Q v x =
      ⨆ s : powersetCard (Fin n) p,
        normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s) * Q ^ (-∑ i ∈ s.1, c v i) := by
  simp [localTwistedSubspaceDet]

/-- The twisted Plücker determinant of a subspace `W ≤ K^n`. -/
def twistedSubspaceDet (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ)
    (W : Submodule K (Fin n → K)) : ℝ :=
  ∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v (fun k ↦ (Module.finBasis K W k : Fin n → K))

theorem localTwistedSubspaceDet_nonneg {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (v : Place K) (x : Fin p → Fin n → K) :
    0 ≤ localTwistedSubspaceDet L c Q v x :=
  Real.iSup_nonneg fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _)

/-- Applying the linear forms `L v` to a linearly independent family `x` preserves linear
independence. -/
theorem linearIndependent_apply_forms {p : ℕ} {l : Fin n → Fin n → K}
    (hl : LinearIndependent K l) {x : Fin p → Fin n → K} (hx : LinearIndependent K x) :
    LinearIndependent K (fun k i ↦ l i ⬝ᵥ x k) := by
  have hunit : IsUnit (Matrix.of l) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [← Pi.basisFun_det_apply]
      exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
        ⟨hl, hl.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hinj : Function.Injective (Matrix.of l).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hfun : (fun k i ↦ l i ⬝ᵥ x k) = (Matrix.of l).mulVecLin ∘ x := by
    ext k i
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact hx.map' _ (LinearMap.ker_eq_bot.mpr hinj)

theorem localTwistedSubspaceDet_pos {p : ℕ} {L : Place K → Fin n → Fin n → K}
    {c : Place K → Fin n → ℝ} {Q : ℝ} (hQ : 0 < Q) {v : Place K}
    (hL : LinearIndependent K (L v)) {x : Fin p → Fin n → K} (hx : LinearIndependent K x) :
    0 < localTwistedSubspaceDet L c Q v x := by
  have hne := (plucker_ne_zero_iff _).mpr (linearIndependent_apply_forms hL hx)
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  exact (mul_pos (normAbs_pos v hs) (Real.rpow_pos_of_pos hQ _)).trans_le <|
    le_ciSup (f := fun s : powersetCard (Fin n) p ↦
      normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s) * Q ^ (-∑ i ∈ s.1, c v i))
      (Set.finite_range _).bddAbove s

/-- Replacing a basis by a linear transformation scales `localTwistedSubspaceDet` by `|det A|_v`. -/
theorem localTwistedSubspaceDet_sum_smul {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (v : Place K)
    (A : Matrix (Fin p) (Fin p) K) (x : Fin p → Fin n → K) :
    localTwistedSubspaceDet L c Q v (fun k ↦ ∑ j, A k j • x j) =
      normAbs v A.det * localTwistedSubspaceDet L c Q v x := by
  have hfun : (fun k i ↦ L v i ⬝ᵥ ∑ j, A k j • x j) =
      fun k ↦ ∑ j, A k j • (fun i ↦ L v i ⬝ᵥ x j) := by
    ext k i
    simp [dotProduct_sum, dotProduct_smul, Finset.sum_apply, smul_eq_mul]
  rw [localTwistedSubspaceDet, localTwistedSubspaceDet, hfun,
    Real.mul_iSup_of_nonneg (normAbs_nonneg v A.det)]
  congr 1 with s
  rw [plucker_sum_smul, map_mul, mul_assoc]

/-- Finite multiplicative support of `localTwistedSubspaceDet`. -/
theorem hasFiniteMulSupport_localTwistedSubspaceDet {S : Finset (Place K)} {p : ℕ}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    (Q : ℝ) {x : Fin p → Fin n → K} (hx : LinearIndependent K x) :
    Function.HasFiniteMulSupport (fun v ↦ localTwistedSubspaceDet L c Q v x) := by
  have hp : plucker x ≠ 0 := (plucker_ne_zero_iff x).mpr hx
  refine (S.finite_toSet.union (hasFiniteMulSupport_iSup_normAbs hp)).subset fun v hv ↦ ?_
  by_cases hvS : v ∈ S
  · exact Or.inl hvS
  · right
    have hcoord : (fun k i ↦ L v i ⬝ᵥ x k) = x := by
      ext k i
      simp [hLout v hvS]
    have hval : localTwistedSubspaceDet L c Q v x = ⨆ s, normAbs v (plucker x s) := by
      simp [localTwistedSubspaceDet, hcoord, hcout v hvS]
    simpa [Function.mem_mulSupport, hval] using hv

/-- `twistedSubspaceDet` is independent of the choice of basis of `W`. -/
theorem twistedSubspaceDet_eq_of_basis {p : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {W : Submodule K (Fin n → K)}
    (b : Module.Basis (Fin p) K W) :
    twistedSubspaceDet L c Q W =
      ∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v (fun k ↦ (b k : Fin n → K)) := by
  have hr : Module.finrank K W = p := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin p)
  subst hr
  set b₀ := Module.finBasis K W
  let A : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K :=
    fun k j ↦ b.repr (b₀ k) j
  have hAb : (fun k ↦ (b₀ k : Fin n → K)) = fun k ↦ ∑ j, A k j • (b j : Fin n → K) := by
    ext k i
    have h := b.sum_repr (b₀ k)
    rw [← h, Submodule.coe_sum, Finset.sum_apply]
    simp [A]
  have hAdet : A.det ≠ 0 := by
    let e := b.equiv b₀ (Equiv.refl _)
    have hmat : Aᵀ = LinearMap.toMatrix b b e.toLinearMap := by
      ext j k
      simp [A, e, LinearMap.toMatrix_apply]
      rfl
    have hne : (LinearMap.toMatrix b b e.toLinearMap).det ≠ 0 :=
      (LinearEquiv.isUnit_det e b b).ne_zero
    rwa [← Matrix.det_transpose, hmat]
  rw [twistedSubspaceDet, hAb]
  simp_rw [localTwistedSubspaceDet_sum_smul]
  exact finprod_mul_eq_right_of_finprod_eq_one (hasFiniteMulSupport_normAbs hAdet)
    (finprod_normAbs_eq_one hAdet)

theorem twistedSubspaceDet_pos {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    {Q : ℝ} (hQ : 0 < Q) (hL : ∀ v, LinearIndependent K (L v)) (W : Submodule K (Fin n → K)) :
    0 < twistedSubspaceDet L c Q W := by
  rw [twistedSubspaceDet]
  by_cases hfin : Function.HasFiniteMulSupport
      (fun v ↦ localTwistedSubspaceDet L c Q v (fun k ↦ (Module.finBasis K W k : Fin n → K)))
  · rw [finprod_eq_prod _ hfin]
    exact Finset.prod_pos fun v _ ↦
      localTwistedSubspaceDet_pos hQ (hL v) (Module.finBasis K W).linearIndependent_coe_basis
  · rw [finprod_of_infinite_mulSupport hfin]
    exact one_pos

/-! ### Local Plücker–Cauchy–Binet estimates -/

/-- Archimedean weight `C ^ (w.mult / [K : ℚ])` at infinite places and `1` at finite places. -/
def placeArchFactor (C : ℝ) (v : Place K) : ℝ :=
  v.elim (fun _ ↦ (1 : ℝ)) (fun w ↦ C ^ ((w.mult : ℝ) / Module.finrank ℚ K))

@[simp]
theorem placeArchFactor_inl (C : ℝ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    placeArchFactor C (Sum.inl v) = 1 := by
  simp [placeArchFactor]

@[simp]
theorem placeArchFactor_inr (C : ℝ) (w : InfinitePlace K) :
    placeArchFactor C (Sum.inr w) = C ^ ((w.mult : ℝ) / Module.finrank ℚ K) := by
  simp [placeArchFactor]

theorem placeArchFactor_nonneg {C : ℝ} (hC : 0 ≤ C) (v : Place K) :
    0 ≤ placeArchFactor C v := by
  cases v with
  | inl _ => simp
  | inr _ =>
    rw [placeArchFactor_inr]
    exact Real.rpow_nonneg hC _

theorem one_le_placeArchFactor {C : ℝ} (hC : 1 ≤ C) (v : Place K) :
    1 ≤ placeArchFactor C v := by
  cases v with
  | inl _ => simp
  | inr _ =>
    rw [placeArchFactor_inr]
    exact Real.one_le_rpow hC (by positivity)

theorem placeArchFactor_le {C : ℝ} (hC : 1 ≤ C) (v : Place K) :
    placeArchFactor C v ≤ C := by
  cases v with
  | inl _ => simpa using hC
  | inr w =>
    rw [placeArchFactor_inr]
    have hle : (w.mult : ℝ) / Module.finrank ℚ K ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr Module.finrank_pos)]
      have hsum : w.mult ≤ ∑ u : InfinitePlace K, u.mult :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      rw [InfinitePlace.sum_mult_eq] at hsum
      exact_mod_cast hsum
    exact (Real.rpow_le_rpow_of_exponent_le hC hle).trans_eq (Real.rpow_one C)

theorem hasFiniteMulSupport_placeArchFactor (C : ℝ) :
    Function.HasFiniteMulSupport (placeArchFactor (K := K) C) := by
  refine hasFiniteMulSupport_sum_type ?_ (Set.toFinite _)
  have h1 : (placeArchFactor (K := K) C ∘ Sum.inl) = fun _ ↦ 1 := by
    ext v; exact placeArchFactor_inl C v
  rw [h1]
  simp [Function.HasFiniteMulSupport]

/-- Product of `placeArchFactor C v` over all places equals `C`. -/
theorem finprod_placeArchFactor_eq {C : ℝ} (hC : 0 < C) :
    ∏ᶠ v : Place K, placeArchFactor C v = C := by
  have hfin_inl : Function.HasFiniteMulSupport (placeArchFactor (K := K) C ∘ Sum.inl) := by
    have h1 : (placeArchFactor (K := K) C ∘ Sum.inl) = fun _ ↦ 1 := by
      ext v; exact placeArchFactor_inl C v
    rw [h1]
    simp [Function.HasFiniteMulSupport]
  rw [finprod_sum_type _ hfin_inl (Set.toFinite _)]
  simp only [placeArchFactor_inl, placeArchFactor_inr, finprod_one, one_mul,
    finprod_eq_prod_of_fintype]
  rw [← Real.rpow_sum_of_pos hC, ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]

/-- Helper: product of reals all `≥ 1` is `≥ 1`. -/
private theorem one_le_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: a single factor of a product of reals all `≥ 1` is at most the product. -/
private theorem single_le_finset_prod_of_one_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    one_le_finset_prod fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hfa : 0 ≤ f a := zero_le_one.trans (hf a ha)
  exact le_mul_of_one_le_right hfa h1

/-- Local bound on `normAbs v` of a finite sum. -/
theorem normAbs_sum_le {ι : Type*} (v : Place K) (s : Finset ι) (f : ι → K) :
    normAbs v (∑ i ∈ s, f i) ≤
      placeArchFactor (max 1 s.card : ℝ) v * ⨆ i : s, normAbs v (f i.1) := by
  classical
  cases v with
  | inl v =>
    simp only [placeArchFactor_inl, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, map_zero]
      exact Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _
    · have : Nonempty s := hne.to_subtype
      have hna : ∀ a b : K, HeightOneSpectrum.adicAbv K v (a + b) ≤
          max (HeightOneSpectrum.adicAbv K v a) (HeightOneSpectrum.adicAbv K v b) := fun a b ↦ by
        have h := (FinitePlace.mk v).add_le a b
        simp only [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h
        exact h
      obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i ↦ HeightOneSpectrum.adicAbv K v (f i)) hne
      have hsum_le : HeightOneSpectrum.adicAbv K v (∑ i ∈ s, f i) ≤
          HeightOneSpectrum.adicAbv K v (f j) := by
        have hsub : ∀ t : Finset ι, (∀ i ∈ t, HeightOneSpectrum.adicAbv K v (f i) ≤
            HeightOneSpectrum.adicAbv K v (f j)) →
            HeightOneSpectrum.adicAbv K v (∑ i ∈ t, f i) ≤
              HeightOneSpectrum.adicAbv K v (f j) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.sum_empty, map_zero]
            exact (HeightOneSpectrum.adicAbv K v).nonneg _
          | insert a t hat ih =>
            intro ht
            rw [Finset.sum_insert hat]
            exact (hna _ _).trans (max_le (ht a (Finset.mem_insert_self a t))
              (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)))
        exact hsub s hmax
      have hpow := Real.rpow_le_rpow ((HeightOneSpectrum.adicAbv K v).nonneg _) hsum_le
        (by positivity : 0 ≤ (1 : ℝ) / Module.finrank ℚ K)
      rw [← normAbs_inl, ← normAbs_inl] at hpow
      exact hpow.trans (le_ciSup (f := fun i : s ↦ normAbs (Sum.inl v) (f i.1))
        (Set.finite_range _).bddAbove ⟨j, hj⟩)
  | inr w =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, map_zero]
      exact mul_nonneg (placeArchFactor_nonneg (by positivity) _)
        (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
    · have : Nonempty s := hne.to_subtype
      obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i ↦ w (f i)) hne
      have htri : w (∑ i ∈ s, f i) ≤ (max 1 s.card : ℝ) * w (f j) := by
        have hsum : ∀ t : Finset ι, w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, w (f i) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat]
            exact (w.1.add_le _ _).trans (add_le_add le_rfl ih)
        calc w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := hsum s
          _ ≤ ∑ _i ∈ s, w (f j) := Finset.sum_le_sum fun i hi ↦ hmax i hi
          _ = (s.card : ℝ) * w (f j) := by simp
          _ ≤ (max 1 s.card : ℝ) * w (f j) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 s.card)
                  (apply_nonneg w _)
      have hpow := Real.rpow_le_rpow (apply_nonneg w _) htri
        (by positivity : 0 ≤ (w.mult : ℝ) / Module.finrank ℚ K)
      rw [Real.mul_rpow (by positivity) (apply_nonneg w _), ← normAbs_inr, ← normAbs_inr,
        ← placeArchFactor_inr] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun i : s ↦ normAbs (Sum.inr w) (f i.1))
          (Set.finite_range _).bddAbove ⟨j, hj⟩)
        (placeArchFactor_nonneg (by positivity) _))

/-- Local determinant bound in `normAbs v`. -/
theorem normAbs_plucker_le {p : ℕ} (v : Place K) (y : Fin p → Fin n → K)
    (t : powersetCard (Fin n) p) :
    normAbs v (plucker y t) ≤
      placeArchFactor (p.factorial : ℝ) v * ∏ a : Fin p, ⨆ j : Fin n, normAbs v (y a j) := by
  classical
  have : Nonempty (Finset.univ : Finset (Equiv.Perm (Fin p))) := ⟨⟨1, Finset.mem_univ 1⟩⟩
  have hdet : plucker y t = ∑ σ : Equiv.Perm (Fin p),
      ((Equiv.Perm.sign σ : ℤ) : K) * ∏ a : Fin p, y (σ a) (ofFinEmbEquiv.symm t a) := by
    rw [plucker_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hdet]
  have h1 := normAbs_sum_le v Finset.univ
    (fun σ : Equiv.Perm (Fin p) ↦ ((Equiv.Perm.sign σ : ℤ) : K) * ∏ a : Fin p,
      y (σ a) (ofFinEmbEquiv.symm t a))
  have hcard : (max 1 (Finset.univ : Finset (Equiv.Perm (Fin p))).card : ℝ) =
      (p.factorial : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast max_eq_right (Nat.factorial_pos p)
  rw [hcard] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (placeArchFactor_nonneg (by positivity) v))
  refine ciSup_le fun σ ↦ ?_
  rw [map_mul, map_prod]
  have hsign : normAbs v (Equiv.Perm.sign σ.1 : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.1) with h | h <;> simp [h]
  rw [hsign, one_mul]
  calc ∏ a : Fin p, normAbs v (y (σ.1 a) (ofFinEmbEquiv.symm t a))
      ≤ ∏ a : Fin p, ⨆ j : Fin n, normAbs v (y (σ.1 a) j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun a _ ↦
          le_ciSup (f := fun j ↦ normAbs v (y (σ.1 a) j)) (Set.finite_range _).bddAbove _
    _ = ∏ a : Fin p, ⨆ j : Fin n, normAbs v (y a j) :=
        Equiv.prod_comp σ.1 (fun a ↦ ⨆ j : Fin n, normAbs v (y a j))

/-- Combined Cauchy–Binet bound on `normAbs v (plucker (l ∘ x) s)`. -/
theorem normAbs_plucker_apply_forms_le {p : ℕ} (v : Place K) (l : Fin n → Fin n → K)
    (x : Fin p → Fin n → K) (s : powersetCard (Fin n) p) :
    normAbs v (plucker (fun k i ↦ l i ⬝ᵥ x k) s) ≤
      placeArchFactor ((2 ^ n * n.factorial : ℕ) : ℝ) v *
        (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
        (⨆ t : powersetCard (Fin n) p, normAbs v (plucker x t)) := by
  classical
  have hpn : p ≤ n := by
    have hc : s.1.card = p := s.2
    have hle : s.1.card ≤ n := by simpa using Finset.card_le_univ s.1
    omega
  have : Nonempty (Finset.univ : Finset (powersetCard (Fin n) p)) := ⟨⟨s, Finset.mem_univ s⟩⟩
  rw [plucker_apply_forms_eq_sum]
  have h1 := normAbs_sum_le v Finset.univ (fun t : powersetCard (Fin n) p ↦
    plucker x t * plucker (fun a j ↦ l (ofFinEmbEquiv.symm s a) j) t)
  have hprod_eq : (∏ a : Fin p, ⨆ j : Fin n, normAbs v (l (ofFinEmbEquiv.symm s a) j)) =
      ∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j) := by
    refine Finset.prod_bij (fun a _ ↦ ofFinEmbEquiv.symm s a) ?_ ?_ ?_ ?_
    · intro a _
      exact (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨a, rfl⟩
    · intro a₁ _ a₂ _ h
      exact (ofFinEmbEquiv.symm s).injective h
    · intro i hi
      obtain ⟨a, ha⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
      exact ⟨a, Finset.mem_univ a, ha⟩
    · intro _ _
      rfl
  have hsup : (⨆ t : (Finset.univ : Finset (powersetCard (Fin n) p)),
      normAbs v (plucker x t.1 * plucker (fun a j ↦ l (ofFinEmbEquiv.symm s a) j) t.1)) ≤
      placeArchFactor (p.factorial : ℝ) v *
      (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
      (⨆ t' : powersetCard (Fin n) p, normAbs v (plucker x t')) := by
    refine ciSup_le fun t ↦ ?_
    rw [map_mul]
    have hpl := normAbs_plucker_le v (fun a j ↦ l (ofFinEmbEquiv.symm s a) j) t.1
    rw [hprod_eq] at hpl
    have hx : normAbs v (plucker x t.1) ≤ ⨆ t', normAbs v (plucker x t') :=
      le_ciSup (f := fun t' ↦ normAbs v (plucker x t')) (Set.finite_range _).bddAbove t.1
    calc normAbs v (plucker x t.1) *
          normAbs v (plucker (fun a j ↦ l (ofFinEmbEquiv.symm s a) j) t.1)
        ≤ (⨆ t', normAbs v (plucker x t')) *
            (placeArchFactor (p.factorial : ℝ) v *
              ∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) :=
          mul_le_mul hx hpl (normAbs_nonneg _ _) (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
      _ = _ := by ring
  have hcard : max 1 (Finset.univ : Finset (powersetCard (Fin n) p)).card ≤ 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card, powersetCard.card, Nat.card_fin]
    exact max_le Nat.one_le_two_pow (Nat.choose_le_two_pow n p)
  have hfac : p.factorial ≤ n.factorial := Nat.factorial_le hpn
  have hpf_mul :
      placeArchFactor (max 1 (Finset.univ : Finset (powersetCard (Fin n) p)).card : ℝ) v *
        placeArchFactor (p.factorial : ℝ) v ≤
        placeArchFactor ((2 ^ n * n.factorial : ℕ) : ℝ) v := by
    cases v with
    | inl _ => simp
    | inr w =>
      simp only [placeArchFactor_inr]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      gcongr
      exact_mod_cast Nat.mul_le_mul hcard hfac
  have hprod_nonneg : 0 ≤ (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
      (⨆ t' : powersetCard (Fin n) p, normAbs v (plucker x t')) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
      (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
  calc normAbs v _
      ≤ placeArchFactor (max 1 (Finset.univ : Finset (powersetCard (Fin n) p)).card : ℝ) v *
          (placeArchFactor (p.factorial : ℝ) v *
            (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
            (⨆ t' : powersetCard (Fin n) p, normAbs v (plucker x t'))) :=
        h1.trans (mul_le_mul_of_nonneg_left hsup (placeArchFactor_nonneg (by positivity) v))
    _ = (placeArchFactor (max 1 (Finset.univ : Finset (powersetCard (Fin n) p)).card : ℝ) v *
          placeArchFactor (p.factorial : ℝ) v) *
          ((∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
            (⨆ t' : powersetCard (Fin n) p, normAbs v (plucker x t'))) := by ring
    _ ≤ placeArchFactor ((2 ^ n * n.factorial : ℕ) : ℝ) v *
          ((∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (l i j)) *
            (⨆ t' : powersetCard (Fin n) p, normAbs v (plucker x t'))) :=
        mul_le_mul_of_nonneg_right hpf_mul hprod_nonneg
    _ = _ := by ring

/-- When a vector `a` has some coordinate equal to `1`, its local sup norm is at least `1` at every
place, and at most its absolute sup height `twistedHeight (coordForms K n) 0 1 a`. -/
theorem one_le_iSup_normAbs_of_exists_eq_one {a : Fin n → K} (ha : ∃ j, a j = 1) (v : Place K) :
    1 ≤ ⨆ j : Fin n, normAbs v (a j) := by
  obtain ⟨j, hj⟩ := ha
  calc (1 : ℝ) = normAbs v (a j) := by simp [hj]
    _ ≤ ⨆ j : Fin n, normAbs v (a j) :=
        le_ciSup (f := fun j ↦ normAbs v (a j)) (Set.finite_range _).bddAbove j

theorem iSup_normAbs_le_twistedHeight_of_exists_eq_one {a : Fin n → K} (ha : ∃ j, a j = 1)
    (v : Place K) :
    ⨆ j : Fin n, normAbs v (a j) ≤ twistedHeight (coordForms K n) 0 1 a := by
  classical
  have ha0 : a ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    intro h
    have := congrFun h j
    simp [hj] at this
  rw [twistedHeight_of_ne_zero ha0]
  simp_rw [twistedLocalHeight_coordForms_zero]
  have hfin := hasFiniteMulSupport_iSup_normAbs ha0
  set T : Finset (Place K) := insert v hfin.toFinset
  have hsub : Function.mulSupport (fun u : Place K ↦ ⨆ j, normAbs u (a j)) ⊆
      (T : Set (Place K)) := by
    intro u hu
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hu))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  exact single_le_finset_prod_of_one_le (fun u _ ↦ one_le_iSup_normAbs_of_exists_eq_one ha u)
    (Finset.mem_insert_self v _)

/-- Relates the global sup-norm Plücker product to `relativeSubspaceHeight W ^ (1 / [K : ℚ])`. -/
theorem finprod_iSup_normAbs_plucker_eq {p : ℕ} {W : Submodule K (Fin n → K)}
    (b : Module.Basis (Fin p) K W) :
    ∏ᶠ v : Place K, ⨆ t : powersetCard (Fin n) p,
        normAbs v (plucker (fun k ↦ (b k : Fin n → K)) t) =
      W.relativeSubspaceHeight ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set x : Fin p → Fin n → K := fun k ↦ (b k : Fin n → K)
  have hx : plucker x ≠ 0 := (plucker_ne_zero_iff x).mpr b.linearIndependent_coe_basis
  have hD : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  rw [Submodule.relativeSubspaceHeight_eq_mulHeight_plucker b,
    mulHeight_eq_finprod_iSup_normalizedAbsValue hx]
  simp_rw [← iSup_normAbs_pow_finrank]
  rw [← finprod_pow (hasFiniteMulSupport_iSup_normAbs hx),
    Real.pow_rpow_inv_natCast (finprod_nonneg fun v ↦
      Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) hD]

omit [NumberField K] in
/-- **Subspace basis characterization**: `plucker (l ∘ b) s ≠ 0` iff `s ∈ localWeightBases`. -/
theorem plucker_apply_forms_ne_zero_iff_mem_localWeightBases {p : ℕ}
    {l : Fin n → Fin n → K} {W : Submodule K (Fin n → K)} (b : Module.Basis (Fin p) K W)
    (s : powersetCard (Fin n) p) :
    plucker (fun k i ↦ l i ⬝ᵥ (b k : Fin n → K)) s ≠ 0 ↔
      s.1 ∈ TauCeti.localWeightBases (fun i ↦ dotForm (l i)) W := by
  classical
  have hrank : Module.finrank K W = p := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin p)
  rw [TauCeti.mem_localWeightBases_iff_linearIndependent_card, hrank]
  have hscard : s.1.card = p := s.2
  simp only [hscard, and_true]
  let M : Matrix (Fin p) (Fin p) K := fun k a ↦ l (ofFinEmbEquiv.symm s a) ⬝ᵥ (b k : Fin n → K)
  have hpl : plucker (fun k i ↦ l i ⬝ᵥ (b k : Fin n → K)) s = M.det := plucker_apply _ s
  rw [hpl, ← Matrix.det_transpose]
  have heq : LinearIndependent K (fun i : s.1 ↦ (dotForm (l i.1)).comp W.subtype) ↔
      LinearIndependent K Mᵀ.row := by
    let e : Fin p ≃ s.1 := Equiv.ofBijective
      (fun a ↦ ⟨ofFinEmbEquiv.symm s a, (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨a, rfl⟩⟩)
      ⟨fun a₁ a₂ h ↦ (ofFinEmbEquiv.symm s).injective (congrArg Subtype.val h),
        fun ⟨i, hi⟩ ↦ by
          obtain ⟨a, ha⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
          exact ⟨a, Subtype.ext ha⟩⟩
    rw [← linearIndependent_equiv e]
    let φ : Module.Dual K W ≃ₗ[K] (Fin p → K) :=
      { toFun f := fun k ↦ f (b k)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun v := b.constr K v
        left_inv f := b.ext fun k ↦ by simp
        right_inv v := funext fun k ↦ by simp }
    have hcomp : (fun a ↦ φ ((dotForm (l (e a).1)).comp W.subtype)) = Mᵀ.row := by
      ext a k
      simp [φ, e, M]
      rfl
    rw [← hcomp]
    constructor
    · intro h
      exact h.map' φ.toLinearMap (LinearEquiv.ker φ)
    · intro h
      have h' := h.map' φ.symm.toLinearMap (LinearEquiv.ker φ.symm)
      simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h'
  rw [heq]
  constructor
  · intro hdet
    have hunit : IsUnit ((Pi.basisFun K (Fin p)).det Mᵀ.row) := by
      rw [Pi.basisFun_det_apply]
      exact isUnit_iff_ne_zero.mpr hdet
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin p))).mpr hunit).1
  · intro hli
    have hunit := (Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin p))).mp
      ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩
    rw [Pi.basisFun_det_apply] at hunit
    exact hunit.ne_zero

/-! ### Global upper and lower bounds for `twistedSubspaceDet` -/

/-- **Upper bound on `twistedSubspaceDet`** in terms of `TauCeti.weight` and `subspaceHeight`. -/
theorem twistedSubspaceDet_le_of_weight {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {M Q : ℝ}
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hM1 : 1 ≤ M) (hQ : 1 ≤ Q) (W : Submodule K (Fin n → K)) :
    twistedSubspaceDet L c Q W ≤
      ((2 ^ n * n.factorial : ℕ) : ℝ) ^ S.card * M ^ (n * S.card) *
        W.subspaceHeight * Q ^ (-TauCeti.weight (dotForms L) c W) := by
  classical
  set b := Module.finBasis K W
  set x : Fin (Module.finrank K W) → Fin n → K := fun k ↦ (b k : Fin n → K)
  have hx : LinearIndependent K x := b.linearIndependent_coe_basis
  have hpl_ne : plucker x ≠ 0 := (plucker_ne_zero_iff x).mpr hx
  have : Nonempty (powersetCard (Fin n) (Module.finrank K W)) := by
    obtain ⟨s, _⟩ := Function.ne_iff.mp hpl_ne
    exact ⟨s⟩
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  set C : ℝ := ((2 ^ n * n.factorial : ℕ) : ℝ)
  have hC1 : 1 ≤ C := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  let factor : Place K → ℝ := fun v ↦
    if v ∈ S then
      C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) *
        (⨆ t, normAbs v (plucker x t))
    else
      ⨆ t, normAbs v (plucker x t)
  have hlocal : ∀ v : Place K, localTwistedSubspaceDet L c Q v x ≤ factor v := by
    intro v
    by_cases hv : v ∈ S
    · simp only [factor, ite_eq_left hv]
      refine ciSup_le fun s ↦ ?_
      by_cases hpl0 : plucker (fun k i ↦ L v i ⬝ᵥ x k) s = 0
      · rw [hpl0, map_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.rpow_nonneg hQpos.le _)) (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
      · have hs_mem := (plucker_apply_forms_ne_zero_iff_mem_localWeightBases b s).mp hpl0
        have hw_le : TauCeti.localWeight (dotForms L v) (c v) W ≤ ∑ i ∈ s.1, c v i :=
          TauCeti.localWeight_le_sum (c v) hs_mem
        have hq_le : Q ^ (-∑ i ∈ s.1, c v i) ≤
            Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) :=
          Real.rpow_le_rpow_of_exponent_le hQ (neg_le_neg hw_le)
        have hcb := normAbs_plucker_apply_forms_le v (L v) x s
        have hpf : placeArchFactor C v ≤ C := placeArchFactor_le hC1 v
        have hMprod : (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (L v i j)) ≤ M ^ n := by
          calc ∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (L v i j)
              ≤ ∏ _i ∈ s.1, M := Finset.prod_le_prod₀
                (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
                (fun i _ ↦ (iSup_normAbs_le_twistedHeight_of_exists_eq_one (hLnorm v hv i) v).trans
                  (hM v hv i))
            _ = M ^ s.1.card := Finset.prod_const M
            _ ≤ M ^ n := pow_le_pow_right₀ hM1 (by simpa using Finset.card_le_univ s.1)
        have hpl_le : normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s) ≤
            C * M ^ n * (⨆ t, normAbs v (plucker x t)) := by
          refine hcb.trans ?_
          have h1 : placeArchFactor C v * (∏ i ∈ s.1, ⨆ j : Fin n, normAbs v (L v i j)) ≤
              C * M ^ n :=
            mul_le_mul hpf hMprod
              (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
              (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
        calc normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s) * Q ^ (-∑ i ∈ s.1, c v i)
            ≤ (C * M ^ n * (⨆ t, normAbs v (plucker x t))) *
                Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) :=
              mul_le_mul hpl_le hq_le (Real.rpow_nonneg hQpos.le _)
                (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
          _ = _ := by ring
    · simp only [factor, ite_eq_right hv]
      have hcoord : (fun k i ↦ L v i ⬝ᵥ x k) = x := by
        ext k i
        simp [hLout v hv]
      simp [localTwistedSubspaceDet, hcoord, hcout v hv]
  have hfin_lhs := hasFiniteMulSupport_localTwistedSubspaceDet hLout hcout Q hx
  have hfin_pl : Function.HasFiniteMulSupport (fun v : Place K ↦ ⨆ t, normAbs v (plucker x t)) :=
    hasFiniteMulSupport_iSup_normAbs hpl_ne
  have hsupp_pref : Function.mulSupport (fun v : Place K ↦
      if v ∈ S then C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) ⊆
      (S : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S := by simpa [Finset.mem_coe] using hvS
    exact hv (by simp [hvS'])
  have hfin_pref : Function.HasFiniteMulSupport (fun v : Place K ↦
      if v ∈ S then C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) :=
    S.finite_toSet.subset hsupp_pref
  have hfactor_eq : factor = fun v ↦
      (if v ∈ S then C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) *
        (⨆ t, normAbs v (plucker x t)) := by
    ext v
    by_cases hv : v ∈ S <;> simp [factor, hv]
  have hfin_rhs : Function.HasFiniteMulSupport factor := by
    rw [hfactor_eq]
    exact hfin_pref.mul hfin_pl
  rw [twistedSubspaceDet]
  calc ∏ᶠ v, localTwistedSubspaceDet L c Q v x
      ≤ ∏ᶠ v, factor v :=
        finprod_le_finprod₀ hfin_lhs (fun v ↦ localTwistedSubspaceDet_nonneg L c hQpos.le v x)
          hfin_rhs hlocal
    _ = (∏ᶠ v, if v ∈ S then C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) *
          (∏ᶠ v, ⨆ t, normAbs v (plucker x t)) := by
        rw [hfactor_eq, finprod_mul_distrib hfin_pref hfin_pl]
    _ = (∏ v ∈ S, (C * M ^ n * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W))) *
          W.relativeSubspaceHeight ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_pref,
          finprod_iSup_normAbs_plucker_eq b]
        congr 1
        refine Finset.prod_congr rfl fun v hv ↦ by simp [hv]
    _ = C ^ S.card * M ^ (n * S.card) *
          Q ^ (-TauCeti.weight (dotForms L) c W) *
          W.relativeSubspaceHeight ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
          ← Real.rpow_sum_of_pos hQpos, ← Finset.sum_neg_distrib,
          weight_eq_sum_finset L hcout W]
    _ ≤ C ^ S.card * M ^ (n * S.card) * W.subspaceHeight *
          Q ^ (-TauCeti.weight (dotForms L) c W) := by
        have hsub := Submodule.relativeSubspaceHeight_rpow_le_subspaceHeight W
        have hnonneg : 0 ≤ C ^ S.card * M ^ (n * S.card) * Q ^ (-TauCeti.weight (dotForms L) c W) :=
          by positivity
        calc _ ≤ C ^ S.card * M ^ (n * S.card) * Q ^ (-TauCeti.weight (dotForms L) c W) *
                W.subspaceHeight := mul_le_mul_of_nonneg_left hsub hnonneg
          _ = _ := by ring

/-- **Lower bound on `twistedSubspaceDet`** via the product formula (Liouville) at each `v ∈ S`. -/
theorem le_twistedSubspaceDet_of_weight {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {M Q : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hM1 : 1 ≤ M) (hQ : 1 ≤ Q) (W : Submodule K (Fin n → K)) :
    (((2 ^ n * n.factorial : ℕ) : ℝ) * M ^ n) ^ (-(S.card : ℝ)) *
        ((2 : ℝ) ^ n)⁻¹ * W.subspaceHeight ^ (1 - (S.card : ℝ)) *
        Q ^ (-TauCeti.weight (dotForms L) c W) ≤
      twistedSubspaceDet L c Q W := by
  classical
  set b := Module.finBasis K W
  set p := Module.finrank K W
  set x : Fin p → Fin n → K := fun k ↦ (b k : Fin n → K)
  have hx : LinearIndependent K x := b.linearIndependent_coe_basis
  have hpl_ne : plucker x ≠ 0 := (plucker_ne_zero_iff x).mpr hx
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  set C : ℝ := ((2 ^ n * n.factorial : ℕ) : ℝ)
  have hCpos : 0 < C := Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hC1 : 1 ≤ C := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  set HV : ℝ := W.relativeSubspaceHeight ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hHV_eq : HV = ∏ᶠ w : Place K, ⨆ t, normAbs w (plucker x t) :=
    (finprod_iSup_normAbs_plucker_eq b).symm
  have hHV_pos : 0 < HV := Real.rpow_pos_of_pos (Submodule.relativeSubspaceHeight_pos W) _
  have hfin_pl : Function.HasFiniteMulSupport (fun w : Place K ↦ ⨆ t, normAbs w (plucker x t)) :=
    hasFiniteMulSupport_iSup_normAbs hpl_ne
  have hpl_pos (w : Place K) : 0 < ⨆ t, normAbs w (plucker x t) := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hpl_ne
    exact (normAbs_pos w ht).trans_le
      (le_ciSup (f := fun t ↦ normAbs w (plucker x t)) (Set.finite_range _).bddAbove t)
  have hsingle : ∀ v ∈ S,
      (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) *
        (⨆ t, normAbs v (plucker x t)) ≤ localTwistedSubspaceDet L c Q v x := by
    intro v hv
    obtain ⟨s0, hs0mem, hs0wt⟩ := TauCeti.exists_localWeight_eq_sum
      (TauCeti.localWeightBases_nonempty (span_dotForms_eq_top (hL v)) W) (c v)
    have hs0card : s0.card = p := TauCeti.card_eq_finrank_of_mem_localWeightBases hs0mem
    let s : powersetCard (Fin n) p := ⟨s0, hs0card⟩
    set α : K := plucker (fun k i ↦ L v i ⬝ᵥ x k) s
    have hαne : α ≠ 0 := (plucker_apply_forms_ne_zero_iff_mem_localWeightBases b s).mpr hs0mem
    let pf : Place K → ℝ := placeArchFactor C
    let Lprod : Place K → ℝ := fun w ↦ ∏ i ∈ s.1, ⨆ j : Fin n, normAbs w (L v i j)
    let xsup : Place K → ℝ := fun w ↦ ⨆ t, normAbs w (plucker x t)
    have hfin_pf : Function.HasFiniteMulSupport pf := hasFiniteMulSupport_placeArchFactor C
    have hfin_Lp : Function.HasFiniteMulSupport Lprod :=
      Function.HasFiniteMulSupport.prod
        (fun i ↦ hasFiniteMulSupport_iSup_normAbs ((hL v).ne_zero i)) s.1
    have hprod_pf : ∏ᶠ w, pf w = C := finprod_placeArchFactor_eq hCpos
    have hprod_Lp : ∏ᶠ w, Lprod w ≤ M ^ n := by
      rw [show (∏ᶠ w, Lprod w) = ∏ i ∈ s.1, ∏ᶠ w, ⨆ j : Fin n, normAbs w (L v i j) from
        finprod_prod_comm s.1 _ fun i _ ↦ hasFiniteMulSupport_iSup_normAbs ((hL v).ne_zero i)]
      calc ∏ i ∈ s.1, ∏ᶠ w, ⨆ j : Fin n, normAbs w (L v i j)
          = ∏ i ∈ s.1, twistedHeight (coordForms K n) 0 1 (L v i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [twistedHeight_of_ne_zero ((hL v).ne_zero i)]
            simp_rw [twistedLocalHeight_coordForms_zero]
        _ ≤ ∏ _i ∈ s.1, M := Finset.prod_le_prod₀
            (fun _ _ ↦ twistedHeight_nonneg zero_le_one _) (fun i _ ↦ hM v hv i)
        _ = M ^ s.1.card := Finset.prod_const M
        _ ≤ M ^ n := pow_le_pow_right₀ hM1 (by simpa using Finset.card_le_univ s.1)
    have hfin_αne :
        Function.HasFiniteMulSupport (fun w : Place K ↦ if w = v then 1 else normAbs w α) :=
      (hasFiniteMulSupport_normAbs hαne).subset fun w hw ↦ by
        by_cases h : w = v
        · simp [h] at hw
        · simpa [h] using hw
    have hα_prod_all : (∏ᶠ w : Place K, if w = v then 1 else normAbs w α) = (normAbs v α)⁻¹ := by
      have h1 := finprod_normAbs_eq_one hαne
      have hsplit : normAbs v α * (∏ᶠ w : Place K, if w = v then 1 else normAbs w α) =
          ∏ᶠ w : Place K, normAbs w α := by
        have hmul : normAbs v α * (∏ᶠ w : Place K, if w = v then 1 else normAbs w α) =
            ∏ᶠ w : Place K, (if w = v then normAbs v α else 1) *
              (if w = v then 1 else normAbs w α) := by
          rw [finprod_mul_distrib
            ((Set.finite_singleton v).subset fun w hw ↦ by
              by_cases h : w = v <;> simp [h] at hw ⊢) hfin_αne]
          congr 1
          rw [finprod_eq_single _ v (fun w hw ↦ by simp [hw])]
          simp
        rw [hmul]
        refine finprod_congr fun w ↦ ?_
        by_cases h : w = v <;> simp [h]
      rw [h1] at hsplit
      exact eq_inv_of_mul_eq_one_right hsplit
    have hfin_xne : Function.HasFiniteMulSupport (fun w : Place K ↦ if w = v then 1 else xsup w) :=
      hfin_pl.subset fun w hw ↦ by
        by_cases h : w = v
        · simp [h] at hw
        · simpa [h] using hw
    have hxne_eq : (∏ᶠ w : Place K, if w = v then 1 else xsup w) = HV * (xsup v)⁻¹ := by
      have hsplit : xsup v * (∏ᶠ w : Place K, if w = v then 1 else xsup w) = HV := by
        rw [hHV_eq]
        have hmul : xsup v * (∏ᶠ w : Place K, if w = v then 1 else xsup w) =
            ∏ᶠ w : Place K, (if w = v then xsup v else 1) * (if w = v then 1 else xsup w) := by
          rw [finprod_mul_distrib
            ((Set.finite_singleton v).subset fun w hw ↦ by
              by_cases h : w = v <;> simp [h] at hw ⊢) hfin_xne]
          congr 1
          rw [finprod_eq_single _ v (fun w hw ↦ by simp [hw])]
          simp
        rw [hmul]
        refine finprod_congr fun w ↦ ?_
        by_cases h : w = v <;> simp [h, xsup]
      rw [← hsplit, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hpl_pos v).ne', one_mul]
    have hupper_ne : (∏ᶠ w : Place K, if w = v then 1 else normAbs w α) ≤
        C * M ^ n * (HV * (xsup v)⁻¹) := by
      have hbound_w : ∀ w : Place K, (if w = v then 1 else normAbs w α) ≤
          (pf w * Lprod w) * (if w = v then 1 else xsup w) := by
        intro w
        by_cases hwv : w = v
        · subst hwv
          simp only [↓reduceIte, mul_one]
          have hLp1 : 1 ≤ Lprod w :=
            one_le_finset_prod fun i _ ↦ one_le_iSup_normAbs_of_exists_eq_one (hLnorm w hv i) w
          exact one_le_mul_of_one_le_of_one_le (one_le_placeArchFactor hC1 w) hLp1
        · simp only [hwv, ↓reduceIte]
          exact normAbs_plucker_apply_forms_le w (L v) x s
      have hnonneg_α : ∀ w : Place K, 0 ≤ (if w = v then 1 else normAbs w α) := fun w ↦ by
        split_ifs
        · exact zero_le_one
        · exact normAbs_nonneg w α
      calc ∏ᶠ w : Place K, (if w = v then 1 else normAbs w α)
          ≤ ∏ᶠ w : Place K, (pf w * Lprod w) * (if w = v then 1 else xsup w) :=
            finprod_le_finprod₀ hfin_αne hnonneg_α
              ((hfin_pf.mul hfin_Lp).mul hfin_xne) hbound_w
        _ = (∏ᶠ w, pf w * Lprod w) * (∏ᶠ w, if w = v then 1 else xsup w) :=
            finprod_mul_distrib (hfin_pf.mul hfin_Lp) hfin_xne
        _ = (∏ᶠ w, pf w) * (∏ᶠ w, Lprod w) * (∏ᶠ w, if w = v then 1 else xsup w) := by
            rw [finprod_mul_distrib hfin_pf hfin_Lp]
        _ ≤ C * M ^ n * (HV * (xsup v)⁻¹) := by
            rw [hprod_pf, hxne_eq]
            gcongr
            exact mul_nonneg hHV_pos.le (inv_nonneg.mpr (hpl_pos v).le)
    rw [hα_prod_all] at hupper_ne
    have hα_lower : (C * M ^ n)⁻¹ * HV⁻¹ * xsup v ≤ normAbs v α := by
      have hinv := inv_anti₀ (inv_pos.mpr (normAbs_pos v hαne)) hupper_ne
      rw [inv_inv] at hinv
      refine le_trans (le_of_eq ?_) hinv
      field_simp [hCpos.ne', (zero_lt_one.trans_le hM1).ne', hHV_pos.ne', (hpl_pos v).ne']
    have hle_sup : normAbs v α * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) ≤
        localTwistedSubspaceDet L c Q v x := by
      change normAbs v α * Q ^ (-TauCeti.localWeight (fun i ↦ dotForm (L v i)) (c v) W) ≤ _
      rw [hs0wt]
      exact le_ciSup (f := fun s' : powersetCard (Fin n) p ↦
        normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ x k) s') * Q ^ (-∑ i ∈ s'.1, c v i))
        (Set.finite_range _).bddAbove s
    calc (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) * xsup v
        = ((C * M ^ n)⁻¹ * HV⁻¹ * xsup v) *
            Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) := by ring
      _ ≤ normAbs v α * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) :=
          mul_le_mul_of_nonneg_right hα_lower (Real.rpow_nonneg hQpos.le _)
      _ ≤ localTwistedSubspaceDet L c Q v x := hle_sup
  let lfactor : Place K → ℝ := fun v ↦
    (if v ∈ S then
      (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W)
    else 1) * (⨆ t, normAbs v (plucker x t))
  have hlhs_le : ∀ v : Place K, lfactor v ≤ localTwistedSubspaceDet L c Q v x := by
    intro v
    by_cases hv : v ∈ S
    · simpa [lfactor, hv] using hsingle v hv
    · have hcoord : (fun k i ↦ L v i ⬝ᵥ x k) = x := by
        ext k i
        simp [hLout v hv]
      simp [lfactor, hv, localTwistedSubspaceDet, hcoord, hcout v hv]
  have hsupp_pref : Function.mulSupport (fun v : Place K ↦
      if v ∈ S then
        (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W)
      else 1) ⊆ (S : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S := by simpa [Finset.mem_coe] using hvS
    exact hv (by simp [hvS'])
  have hfin_pref : Function.HasFiniteMulSupport (fun v : Place K ↦
      if v ∈ S then
        (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W)
      else 1) :=
    S.finite_toSet.subset hsupp_pref
  have hfin_l : Function.HasFiniteMulSupport lfactor := hfin_pref.mul hfin_pl
  have hfin_r := hasFiniteMulSupport_localTwistedSubspaceDet hLout hcout Q hx
  have hprod_le : ∏ᶠ v, lfactor v ≤ twistedSubspaceDet L c Q W := by
    rw [twistedSubspaceDet_eq_of_basis L c Q b]
    exact finprod_le_finprod₀ hfin_l (fun v ↦ by
      dsimp only [lfactor]
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.rpow_nonneg hQpos.le _)) (hpl_pos v).le
      · exact mul_nonneg zero_le_one (hpl_pos v).le) hfin_r hlhs_le
  have hprod_eval : ∏ᶠ v, lfactor v =
      (C * M ^ n) ^ (-(S.card : ℝ)) * HV ^ (1 - (S.card : ℝ)) *
        Q ^ (-TauCeti.weight (dotForms L) c W) := by
    rw [finprod_mul_distrib hfin_pref hfin_pl, ← hHV_eq,
      finprod_eq_prod_of_mulSupport_subset _ hsupp_pref]
    have hS : (∏ v ∈ S, if v ∈ S then
        (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) =
        ((C * M ^ n)⁻¹) ^ S.card * (HV⁻¹) ^ S.card * Q ^ (-TauCeti.weight (dotForms L) c W) := by
      have hcongr : (∏ v ∈ S, if v ∈ S then
          (C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W) else 1) =
          ∏ v ∈ S, ((C * M ^ n)⁻¹ * HV⁻¹ * Q ^ (-TauCeti.localWeight (dotForms L v) (c v) W)) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [hv]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, ← Real.rpow_sum_of_pos hQpos, Finset.sum_neg_distrib,
        weight_eq_sum_finset L hcout W]
    have h1 : (C * M ^ n) ^ (-(S.card : ℝ)) = ((C * M ^ n)⁻¹) ^ S.card := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    have h2 : HV ^ (1 - (S.card : ℝ)) = HV * (HV⁻¹) ^ S.card := by
      rw [Real.rpow_sub hHV_pos, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hS, h1, h2]
    ring
  have hHV_to_H2 : ((2 : ℝ) ^ n)⁻¹ * W.subspaceHeight ^ (1 - (S.card : ℝ)) ≤
      HV ^ (1 - (S.card : ℝ)) := by
    have hH2_le_HV : W.subspaceHeight ≤ (2 : ℝ) ^ n * HV := by
      have h := Submodule.subspaceHeight_le_sqrt_choose_mul_relativeSubspaceHeight_rpow W
      have hch : Real.sqrt ((Nat.card (Fin n)).choose p) ≤ (2 : ℝ) ^ n := by
        rw [Nat.card_fin]
        have h21 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.two_pow_pos n)
        calc Real.sqrt (n.choose p) ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_le_two_pow n p)
          _ ≤ Real.sqrt (((2 ^ n : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ)) :=
              Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) h21)
          _ = ((2 ^ n : ℕ) : ℝ) := Real.sqrt_mul_self (by positivity)
          _ = (2 : ℝ) ^ n := by norm_cast
      exact h.trans (mul_le_mul_of_nonneg_right hch hHV_pos.le)
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · rw [hS0, Nat.cast_zero, sub_zero, Real.rpow_one, Real.rpow_one]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hH2_le_HV
    · have hexp : 1 - (S.card : ℝ) ≤ 0 := by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hSpos
        linarith
      have h1 : W.subspaceHeight ^ (1 - (S.card : ℝ)) ≤ HV ^ (1 - (S.card : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hHV_pos
          (Submodule.relativeSubspaceHeight_rpow_le_subspaceHeight W) hexp
      have h2inv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
        exact_mod_cast Nat.one_le_two_pow)
      calc ((2 : ℝ) ^ n)⁻¹ * W.subspaceHeight ^ (1 - (S.card : ℝ))
          ≤ 1 * W.subspaceHeight ^ (1 - (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right h2inv
              (Real.rpow_nonneg (Submodule.subspaceHeight_pos W).le _)
        _ = W.subspaceHeight ^ (1 - (S.card : ℝ)) := one_mul _
        _ ≤ HV ^ (1 - (S.card : ℝ)) := h1
  calc (C * M ^ n) ^ (-(S.card : ℝ)) * ((2 : ℝ) ^ n)⁻¹ *
          W.subspaceHeight ^ (1 - (S.card : ℝ)) * Q ^ (-TauCeti.weight (dotForms L) c W)
      = (C * M ^ n) ^ (-(S.card : ℝ)) *
          (((2 : ℝ) ^ n)⁻¹ * W.subspaceHeight ^ (1 - (S.card : ℝ))) *
          Q ^ (-TauCeti.weight (dotForms L) c W) := by ring
    _ ≤ (C * M ^ n) ^ (-(S.card : ℝ)) * HV ^ (1 - (S.card : ℝ)) *
          Q ^ (-TauCeti.weight (dotForms L) c W) := by gcongr
    _ = ∏ᶠ v, lfactor v := hprod_eval.symm
    _ ≤ twistedSubspaceDet L c Q W := hprod_le

/-- **Key Height Lower Bound from Evertse–Ferretti Filtration**: if `twistedSubspaceDet L c Q W`
is at most `B * twistedSubspaceDet L c Q (W ⊓ maxWeightSubspace L c Q)`, then the cancellation of
`subspaceHeight (W ⊓ maxWeightSubspace L c Q)` forces `S.card * subspaceLogHeight W` to be large! -/
theorem subspaceLogHeight_ge_of_twistedSubspaceDet_le {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {M Q B : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hM1 : 1 ≤ M) (hQ : 1 ≤ Q) (hB : 0 < B) (W : Submodule K (Fin n → K))
    (hratio : twistedSubspaceDet L c Q W ≤
      B * twistedSubspaceDet L c Q (W ⊓ maxWeightSubspace L c Q)) :
    -Real.log B - (2 * S.card : ℝ) * Real.log ((2 ^ n * n.factorial : ℕ) : ℝ) -
        (n : ℝ) * Real.log 2 - (2 * n * S.card : ℝ) * Real.log M ≤
      (S.card : ℝ) * W.subspaceLogHeight := by
  set U := W ⊓ maxWeightSubspace L c Q
  set C : ℝ := ((2 ^ n * n.factorial : ℕ) : ℝ)
  have hCpos : 0 < C := Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hlow := le_twistedSubspaceDet_of_weight hL hLout hcout hLnorm hM hM1 hQ W
  have hup := twistedSubspaceDet_le_of_weight hLout hcout hLnorm hM hM1 hQ U
  have hcomb : (C * M ^ n) ^ (-(S.card : ℝ)) * ((2 : ℝ) ^ n)⁻¹ *
        W.subspaceHeight ^ (1 - (S.card : ℝ)) * Q ^ (-TauCeti.weight (dotForms L) c W) ≤
      B * (C ^ S.card * M ^ (n * S.card) * U.subspaceHeight *
        Q ^ (-TauCeti.weight (dotForms L) c U)) :=
    hlow.trans (hratio.trans (mul_le_mul_of_nonneg_left hup hB.le))
  have hlpos : 0 < (C * M ^ n) ^ (-(S.card : ℝ)) * ((2 : ℝ) ^ n)⁻¹ *
        W.subspaceHeight ^ (1 - (S.card : ℝ)) * Q ^ (-TauCeti.weight (dotForms L) c W) := by
    have := Submodule.subspaceHeight_pos W
    positivity
  have hlog := Real.log_le_log hlpos hcomb
  have hH2W := Submodule.subspaceHeight_pos W
  have hH2U := Submodule.subspaceHeight_pos U
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hB.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hH2U.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),
    Real.log_mul hCpos.ne' (by positivity),
    Real.log_pow, Real.log_inv, Real.log_pow,
    Real.log_rpow hH2W, Real.log_rpow hQpos,
    Real.log_pow, Real.log_pow, Real.log_rpow hQpos] at hlog
  rw [← Submodule.subspaceLogHeight_eq_log_subspaceHeight,
    ← Submodule.subspaceLogHeight_eq_log_subspaceHeight] at hlog
  have hgap := weightGap_le_weightGap_inf_maxWeightSubspace hL hcout hQ W
  dsimp only [weightGap] at hgap
  push_cast at hlog
  linarith

end NumberField
