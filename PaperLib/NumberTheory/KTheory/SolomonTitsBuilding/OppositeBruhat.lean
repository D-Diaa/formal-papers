module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.ApartmentChamber
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Opposite Chambers and Unitriangular Bruhat Parametrization

Following Quillen (1973, §2), Borel–Serre (1973, §8), and Weibel (*The K-Book*, Ch. IV.8–9 & V.8),
this module establishes the canonical unitriangular Bruhat parametrization of `OppositeChamber F n`
over any division ring `F` and computes its exact finite-field cardinality:

* `StrictlyLowerTriangularMatrix`, `unitriangularVec`, and `unitriangularBasis`: strictly
  lower-triangular `n × n` matrices `{M // ∀ i j, i ≤ j → M i j = 0}` and their associated
  lower-unitriangular `F`-bases of `Fin n → F`.
* `strictlyLowerToOppositeChamber`, `oppositeChamberToStrictlyLower`, and
  `oppositeChamberEquivStrictlyLower`: mutually inverse bijections establishing
  `OppositeChamber F n ≃ {M : Matrix (Fin n) (Fin n) F // ∀ i j, i ≤ j → M i j = 0}`.
* `card_strictlyLowerTriangularMatrix` and `card_oppositeChamber`: exact cardinality formula
  `Fintype.card (OppositeChamber F n) = (Fintype.card F) ^ (n * (n - 1) / 2)`.
* `card_oppositeChamber_zmod2_two` (`= 2`), `card_oppositeChamber_zmod2_three` (`= 8`), concrete
  witnesses over `ℚ` and `ZMod 2`, and the parabolic sharpness counterexample
  `not_isOppositeToStandard_ratParabolicFlag3` in `ℚ^3`.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

universe u

/-! ### 1. Strictly lower-triangular matrices and lower-unitriangular bases -/

/-- Over a finite division ring `F`, `OppositeChamber F n` is finite
(`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable instance OppositeChamber.instFintype (F : Type u) [DivisionRing F] [Fintype F]
    (n : ℕ) : Fintype (OppositeChamber F n) := by
  have hfin : Finite {C : CompleteFlag F (Fin n → F) n // IsOppositeToStandard F n C} :=
    Subtype.finite
  exact @Fintype.ofFinite {C : CompleteFlag F (Fin n → F) n // IsOppositeToStandard F n C} hfin

/-- The space of strictly lower-triangular `n × n` matrices `{M // ∀ i j, i ≤ j → M i j = 0}`
(`\label{def:stb-strictly-lower-triangular}`). -/
def StrictlyLowerTriangularMatrix (F : Type u) [Zero F] (n : ℕ) : Type u :=
  {M : Matrix (Fin n) (Fin n) F // ∀ i j : Fin n, i ≤ j → M i j = 0}

namespace StrictlyLowerTriangularMatrix

@[ext]
theorem ext {F : Type u} [Zero F] {n : ℕ} {M₁ M₂ : StrictlyLowerTriangularMatrix F n}
    (h : ∀ i j : Fin n, M₁.1 i j = M₂.1 i j) : M₁ = M₂ :=
  Subtype.ext (Matrix.ext h)

/-- Zero strictly lower-triangular matrix (`\label{def:stb-strictly-lower-triangular}`). -/
def zero (F : Type u) [Zero F] (n : ℕ) : StrictlyLowerTriangularMatrix F n :=
  ⟨0, fun _ _ _ ↦ rfl⟩

@[simp]
theorem zero_apply (F : Type u) [Zero F] (n : ℕ) (i j : Fin n) :
    (zero F n).1 i j = 0 :=
  rfl

/-- `Fintype` structure on `StrictlyLowerTriangularMatrix F n` over a finite type `F`. -/
noncomputable instance instFintype (F : Type u) [Zero F] [Fintype F] (n : ℕ) :
    Fintype (StrictlyLowerTriangularMatrix F n) := by
  have hfin : Finite {M : Matrix (Fin n) (Fin n) F // ∀ i j : Fin n, i ≤ j → M i j = 0} :=
    Subtype.finite
  exact @Fintype.ofFinite {M : Matrix (Fin n) (Fin n) F // ∀ i j : Fin n, i ≤ j → M i j = 0} hfin

end StrictlyLowerTriangularMatrix

section UnitriangularBijection

variable {F : Type u} [DivisionRing F]

/-- The `p`-th lower-unitriangular vector `u_M(p) = e_p + ∑_{q < p} M_{p, q} e_q` in `Fin n → F`
(`\label{def:stb-strictly-lower-triangular}`). -/
def unitriangularVec {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) (p : Fin n) :
    Fin n → F :=
  fun q ↦ if q = p then 1 else M.1 p q

@[simp]
theorem unitriangularVec_self {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) (p : Fin n) :
    unitriangularVec M p p = 1 := by
  simp [unitriangularVec]

theorem unitriangularVec_of_lt {n : ℕ} (M : StrictlyLowerTriangularMatrix F n)
    {p q : Fin n} (hqp : q < p) :
    unitriangularVec M p q = M.1 p q := by
  have hne : q ≠ p := ne_of_lt hqp
  simp [unitriangularVec, hne]

theorem unitriangularVec_of_gt {n : ℕ} (M : StrictlyLowerTriangularMatrix F n)
    {p q : Fin n} (hpq : p < q) :
    unitriangularVec M p q = 0 := by
  have hne : q ≠ p := ne_of_gt hpq
  simp only [unitriangularVec, hne, ↓reduceIte]
  exact M.2 p q hpq.le

/-- Any linear combination of `unitriangularVec M` vanishing on all coordinates `≥ k` has
vanishing coefficients on all indices `≥ k` (`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem coeff_eq_zero_of_sum_unitriangularVec_eq_zero {n : ℕ}
    (M : StrictlyLowerTriangularMatrix F n) (c : Fin n → F) (k : ℕ)
    (hsupp : ∀ p : Fin n, p.val < k → c p = 0)
    (hval : ∀ q : Fin n, k ≤ q.val → (∑ p : Fin n, c p • unitriangularVec M p) q = 0) :
    c = 0 := by
  classical
  by_contra hne
  have hex : ∃ p : Fin n, c p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦ c p ≠ 0
  have hSne : S.Nonempty := by
    rcases hex with ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let pmax : Fin n := S.max' hSne
  have hpmax_mem : pmax ∈ S := Finset.max'_mem S hSne
  have hpmax_ne : c pmax ≠ 0 := (Finset.mem_filter.mp hpmax_mem).2
  have hpmax_ge : k ≤ pmax.val := by
    by_contra hlt
    exact hpmax_ne (hsupp pmax (Nat.lt_of_not_ge hlt))
  have heval := hval pmax hpmax_ge
  rw [Finset.sum_apply, Finset.sum_eq_single pmax] at heval
  · simp only [Pi.smul_apply, unitriangularVec_self, smul_eq_mul, mul_one] at heval
    exact hpmax_ne heval
  · intro p _ hp_ne
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy p pmax with hlt | rfl | hgt
    · rw [unitriangularVec_of_gt M hlt, mul_zero]
    · exact absurd rfl hp_ne
    · have hp_not : p ∉ S := fun hmem ↦ not_le_of_gt hgt (Finset.le_max' S p hmem)
      have hcp : c p = 0 := by
        simpa [S] using hp_not
      rw [hcp, zero_mul]
  · intro habs
    exact absurd (Finset.mem_univ pmax) habs

/-- The family `unitriangularVec M` is linearly independent over `F`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem linearIndependent_unitriangularVec {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) :
    LinearIndependent F (unitriangularVec M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' :=
    coeff_eq_zero_of_sum_unitriangularVec_eq_zero M c 0
      (fun p hp ↦ absurd hp (Nat.not_lt_zero p.val))
      (fun q _ ↦ congrFun hc q)
  intro p
  exact congrFun hc' p

/-- Ordered `F`-basis of `Fin n → F` formed by `unitriangularVec M`
(`\label{def:stb-strictly-lower-triangular}`). -/
noncomputable def unitriangularBasis {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) :
    Module.Basis (Fin n) F (Fin n → F) :=
  basisOfLinearIndependentOfCardEqFinrank' (unitriangularVec M)
    (linearIndependent_unitriangularVec M)
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

@[simp]
theorem unitriangularBasis_apply {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) (p : Fin n) :
    unitriangularBasis M p = unitriangularVec M p := by
  simp [unitriangularBasis]

theorem mem_prefixProperFinset_revPerm_iff {n : ℕ} (j : Fin (n - 1)) (p : Fin n) :
    p ∈ (prefixProperFinset Fin.revPerm j).1 ↔ n - 1 - j.val ≤ p.val := by
  rw [mem_prefixProperFinset_iff]
  simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
  have hp : p.val < n := p.isLt
  have hj : j.val < n - 1 := j.isLt
  omega

/-- For every strictly lower-triangular matrix `M`, the reversed-order flag of
`unitriangularBasis M` is opposite to the standard flag
(`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem isOppositeToStandard_unitriangular {n : ℕ} (M : StrictlyLowerTriangularMatrix F n) :
    IsOppositeToStandard F n (basisCompleteFlag (unitriangularBasis M) Fin.revPerm) := by
  intro j
  rw [Submodule.disjoint_def]
  intro x hxU hxW
  rw [basisCompleteFlag_flag_toSubmodule, basisSpanSubspace_eq] at hxW
  have hx_sum :
      ∃ c : Fin n → F,
        (∀ p : Fin n, p.val < n - 1 - j.val → c p = 0) ∧
          x = ∑ p : Fin n, c p • unitriangularVec M p := by
    refine ⟨fun p ↦ (unitriangularBasis M).repr x p, ?_, ?_⟩
    · intro p hp
      have hp_not : p ∉ (prefixProperFinset Fin.revPerm j).1 := by
        rw [mem_prefixProperFinset_revPerm_iff]
        omega
      rw [← basisSpanSubspace_eq, mem_basisSpanSubspace_iff] at hxW
      exact hxW p hp_not
    · conv_lhs => rw [← (unitriangularBasis M).sum_repr x]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [unitriangularBasis_apply]
  rcases hx_sum with ⟨c, hsupp, rfl⟩
  have hval : ∀ q : Fin n, n - 1 - j.val ≤ q.val →
      (∑ p : Fin n, c p • unitriangularVec M p) q = 0 := by
    intro q hq
    exact mem_standardSubspace_iff.mp hxU q hq
  have hc0 : c = 0 :=
    coeff_eq_zero_of_sum_unitriangularVec_eq_zero M c (n - 1 - j.val) hsupp hval
  simp [hc0]

/-- Forward Bruhat map sending a strictly lower-triangular matrix `M` to its associated opposite
chamber `Φ(M)` (`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def strictlyLowerToOppositeChamber {n : ℕ}
    (M : StrictlyLowerTriangularMatrix F n) : OppositeChamber F n :=
  ⟨basisCompleteFlag (unitriangularBasis M) Fin.revPerm, isOppositeToStandard_unitriangular M⟩

@[simp]
theorem strictlyLowerToOppositeChamber_flag_toSubmodule {n : ℕ}
    (M : StrictlyLowerTriangularMatrix F n) (j : Fin (n - 1)) :
    ((strictlyLowerToOppositeChamber M).1.flag j).toSubmodule =
      basisSpanSubspace (unitriangularBasis M) (prefixProperFinset Fin.revPerm j).1 :=
  rfl

/-! ### 2. Tail coordinate projections and inverse Bruhat map -/

/-- Linear projection `(Fin n → F) →ₗ[F] ({r : Fin n // p ≤ r} → F)` onto coordinates `≥ p`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
def tailCoordProj {n : ℕ} (p : Fin n) :
    (Fin n → F) →ₗ[F] ({r : Fin n // p ≤ r} → F) where
  toFun v r := v r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem tailCoordProj_apply {n : ℕ} (p : Fin n) (v : Fin n → F)
    (r : {r : Fin n // p ≤ r}) :
    tailCoordProj p v r = v r.1 :=
  rfl

/-- Indicator vector `δ_p` on the tail index subtype `{r : Fin n // p ≤ r}`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
def tailIndicator {n : ℕ} (p : Fin n) : {r : Fin n // p ≤ r} → F :=
  fun r ↦ if r.1 = p then 1 else 0

@[simp]
theorem tailIndicator_apply {n : ℕ} (p : Fin n) (r : {r : Fin n // p ≤ r}) :
    tailIndicator (F := F) p r = if r.1 = p then 1 else 0 :=
  rfl

/-- Equivalence between `{r : Fin n // p ≤ r}` and `Fin (n - p.val)`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
def tailSubtypeEquivFin {n : ℕ} (p : Fin n) :
    {r : Fin n // p ≤ r} ≃ Fin (n - p.val) where
  toFun r :=
    ⟨r.1.val - p.val, by
      have hr_lt : r.1.val < n := r.1.isLt
      have hpr : p.val ≤ r.1.val := Fin.le_iff_val_le_val.mp r.2
      omega⟩
  invFun k :=
    ⟨⟨k.val + p.val, by
      have hk_lt : k.val < n - p.val := k.isLt
      have hp_lt : p.val < n := p.isLt
      omega⟩, by
      rw [Fin.le_iff_val_le_val]
      change p.val ≤ k.val + p.val
      omega⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    have hpr : p.val ≤ r.1.val := Fin.le_iff_val_le_val.mp r.2
    change r.1.val - p.val + p.val = r.1.val
    omega
  right_inv k := by
    apply Fin.ext
    change k.val + p.val - p.val = k.val
    omega

theorem card_tailSubtype {n : ℕ} (p : Fin n) :
    Fintype.card {r : Fin n // p ≤ r} = n - p.val := by
  rw [Fintype.card_congr (tailSubtypeEquivFin p), Fintype.card_fin]

/-- For `C : OppositeChamber F n` and `1 ≤ p.val` (with `j_p = n - 1 - p.val`), restricting
`tailCoordProj p` to `W_{j_p}` is a linear isomorphism
(`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def oppositeTailLinearEquiv {n : ℕ} (C : OppositeChamber F n) (p : Fin n)
    (hp : 1 ≤ p.val) :
    ((C.1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule) ≃ₗ[F]
      ({r : Fin n // p ≤ r} → F) := by
  let jp : Fin (n - 1) := ⟨n - 1 - p.val, by omega⟩
  have hjp_val : jp.val = n - 1 - p.val := rfl
  have hp_lt : p.val < n := p.isLt
  let Wp : Submodule F (Fin n → F) := (C.1.flag jp).toSubmodule
  let f : Wp →ₗ[F] ({r : Fin n // p ≤ r} → F) := (tailCoordProj (F := F) p).domRestrict Wp
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hwU : w.1 ∈ standardSubspace F n (n - 1 - jp.val) := by
      rw [mem_standardSubspace_iff]
      intro r hr
      have hpr : p ≤ r := by
        rw [Fin.le_iff_val_le_val]
        omega
      exact congrFun hw ⟨r, hpr⟩
    have hdisj := C.2 jp
    rw [Submodule.disjoint_def] at hdisj
    have hw0 : w.1 = 0 := hdisj w.1 hwU w.2
    exact Subtype.ext hw0
  have hdim_eq :
      Module.finrank F Wp = Module.finrank F ({r : Fin n // p ≤ r} → F) := by
    rw [C.1.finrank_flag jp, hjp_val, Module.finrank_fintype_fun_eq_card, card_tailSubtype]
    omega
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    have hrk : Module.finrank F (LinearMap.range f) =
        Module.finrank F ({r : Fin n // p ≤ r} → F) :=
      (LinearMap.finrank_range_of_inj hinj).trans hdim_eq
    exact Submodule.eq_of_le_of_finrank_eq le_top
      (hrk.trans (finrank_top F ({r : Fin n // p ≤ r} → F)).symm)
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp]
theorem oppositeTailLinearEquiv_apply {n : ℕ} (C : OppositeChamber F n) (p : Fin n)
    (hp : 1 ≤ p.val)
    (w : (C.1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule)
    (r : {r : Fin n // p ≤ r}) :
    oppositeTailLinearEquiv C p hp w r = w.1 r.1 :=
  rfl

/-- Canonical normalized vector `v_p(C) ∈ W_{n - 1 - p}` satisfying `v_p(C) p = 1` and
`v_p(C) r = 0` for `p < r` (`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def oppositePivotVec {n : ℕ} (C : OppositeChamber F n) (p : Fin n)
    (hp : 1 ≤ p.val) : Fin n → F :=
  ((oppositeTailLinearEquiv C p hp).symm (tailIndicator p)).1

theorem oppositePivotVec_mem {n : ℕ} (C : OppositeChamber F n) (p : Fin n) (hp : 1 ≤ p.val) :
    oppositePivotVec C p hp ∈ (C.1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule :=
  ((oppositeTailLinearEquiv C p hp).symm (tailIndicator p)).2

theorem oppositePivotVec_apply_of_le {n : ℕ} (C : OppositeChamber F n) (p : Fin n)
    (hp : 1 ≤ p.val) {r : Fin n} (hpr : p ≤ r) :
    oppositePivotVec C p hp r = if r = p then 1 else 0 := by
  have heq := (oppositeTailLinearEquiv C p hp).apply_symm_apply (tailIndicator p)
  exact congrFun heq ⟨r, hpr⟩

@[simp]
theorem oppositePivotVec_self {n : ℕ} (C : OppositeChamber F n) (p : Fin n) (hp : 1 ≤ p.val) :
    oppositePivotVec C p hp p = 1 := by
  rw [oppositePivotVec_apply_of_le C p hp le_rfl]
  simp

theorem oppositePivotVec_of_gt {n : ℕ} (C : OppositeChamber F n) (p : Fin n) (hp : 1 ≤ p.val)
    {r : Fin n} (hpr : p < r) :
    oppositePivotVec C p hp r = 0 := by
  rw [oppositePivotVec_apply_of_le C p hp hpr.le]
  simp [ne_of_gt hpr]

/-- Uniqueness of `oppositePivotVec C p hp` in `W_{n - 1 - p}`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem eq_oppositePivotVec_of_mem {n : ℕ} (C : OppositeChamber F n) (p : Fin n)
    (hp : 1 ≤ p.val) {v : Fin n → F}
    (hv_mem : v ∈ (C.1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule)
    (hv_self : v p = 1) (hv_gt : ∀ r : Fin n, p < r → v r = 0) :
    v = oppositePivotVec C p hp := by
  let w : (C.1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule := ⟨v, hv_mem⟩
  have himg : oppositeTailLinearEquiv C p hp w = tailIndicator p := by
    ext ⟨r, hpr⟩
    rw [oppositeTailLinearEquiv_apply, tailIndicator_apply]
    rcases eq_or_lt_of_le hpr with rfl | hlt
    · simpa using hv_self
    · simpa [ne_of_gt hlt] using hv_gt r hlt
  have hw_eq : w = (oppositeTailLinearEquiv C p hp).symm (tailIndicator p) := by
    rw [← himg, LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val hw_eq

/-- Inverse Bruhat map extracting the canonical strictly lower-triangular matrix `M(C)` from an
opposite chamber `C` (`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def oppositeChamberToStrictlyLower {n : ℕ} (C : OppositeChamber F n) :
    StrictlyLowerTriangularMatrix F n :=
  ⟨fun p q ↦
    if hqp : q < p then
      oppositePivotVec C p (by
        have hlt : q.val < p.val := Fin.lt_def.mp hqp
        omega) q
    else 0,
    fun p q hpq ↦ dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hpq)⟩

theorem unitriangularVec_oppositeChamberToStrictlyLower {n : ℕ} (C : OppositeChamber F n)
    (p : Fin n) (hp : 1 ≤ p.val) :
    unitriangularVec (oppositeChamberToStrictlyLower C) p = oppositePivotVec C p hp := by
  ext q
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · rw [unitriangularVec_of_lt _ hlt]
    simp [oppositeChamberToStrictlyLower, hlt]
  · rw [unitriangularVec_self, oppositePivotVec_self]
  · rw [unitriangularVec_of_gt _ hgt, oppositePivotVec_of_gt C p hp hgt]

theorem oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber {n : ℕ}
    (M : StrictlyLowerTriangularMatrix F n) :
    oppositeChamberToStrictlyLower (strictlyLowerToOppositeChamber M) = M := by
  ext p q
  by_cases hqp : q < p
  · have hlt_val : q.val < p.val := Fin.lt_def.mp hqp
    have hp_lt : p.val < n := p.isLt
    have hp : 1 ≤ p.val := by omega
    have hu_mem :
        unitriangularVec M p ∈
          ((strictlyLowerToOppositeChamber M).1.flag ⟨n - 1 - p.val, by omega⟩).toSubmodule := by
      rw [strictlyLowerToOppositeChamber_flag_toSubmodule, ← unitriangularBasis_apply,
        self_mem_basisSpanSubspace_iff, mem_prefixProperFinset_revPerm_iff]
      change n - 1 - (n - 1 - p.val) ≤ p.val
      omega
    have hu_eq :
        unitriangularVec M p =
          oppositePivotVec (strictlyLowerToOppositeChamber M) p hp :=
      eq_oppositePivotVec_of_mem (strictlyLowerToOppositeChamber M) p hp hu_mem
        (unitriangularVec_self M p) (fun r hpr ↦ unitriangularVec_of_gt M hpr)
    simp only [oppositeChamberToStrictlyLower, hqp, ↓reduceDIte]
    rw [← hu_eq, unitriangularVec_of_lt M hqp]
  · have hpq : p ≤ q := not_lt.mp hqp
    simp only [oppositeChamberToStrictlyLower, hqp, ↓reduceDIte]
    exact (M.2 p q hpq).symm

theorem strictlyLowerToOppositeChamber_oppositeChamberToStrictlyLower {n : ℕ}
    (C : OppositeChamber F n) :
    strictlyLowerToOppositeChamber (oppositeChamberToStrictlyLower C) = C := by
  apply Subtype.ext
  ext j : 2
  apply ProperSubspace.ext
  let M := oppositeChamberToStrictlyLower C
  change ((strictlyLowerToOppositeChamber M).1.flag j).toSubmodule = (C.1.flag j).toSubmodule
  have hle :
      ((strictlyLowerToOppositeChamber M).1.flag j).toSubmodule ≤ (C.1.flag j).toSubmodule := by
    rw [strictlyLowerToOppositeChamber_flag_toSubmodule, basisSpanSubspace_eq, Submodule.span_le]
    rintro v ⟨p, hp_mem, rfl⟩
    rw [Finset.mem_coe, mem_prefixProperFinset_revPerm_iff] at hp_mem
    have hj_lt : j.val < n - 1 := j.isLt
    have hp_lt : p.val < n := p.isLt
    have hp1 : 1 ≤ p.val := by omega
    rw [unitriangularBasis_apply, unitriangularVec_oppositeChamberToStrictlyLower C p hp1]
    let jp : Fin (n - 1) := ⟨n - 1 - p.val, by omega⟩
    have hjp_le : jp ≤ j := by
      rw [Fin.le_iff_val_le_val]
      change n - 1 - p.val ≤ j.val
      omega
    have hsub : (C.1.flag jp).toSubmodule ≤ (C.1.flag j).toSubmodule :=
      C.1.strictMono_flag.monotone hjp_le
    exact hsub (oppositePivotVec_mem C p hp1)
  have hdim :
      Module.finrank F ((strictlyLowerToOppositeChamber M).1.flag j).toSubmodule =
        Module.finrank F (C.1.flag j).toSubmodule := by
    rw [(strictlyLowerToOppositeChamber M).1.finrank_flag j, C.1.finrank_flag j]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

end UnitriangularBijection

/-- Canonical Bruhat bijection between `OppositeChamber F n` and strictly lower-triangular `n × n`
matrices `{M : Matrix (Fin n) (Fin n) F // ∀ i j, i ≤ j → M i j = 0}` over any division ring `F`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def oppositeChamberEquivStrictlyLower (F : Type u) [DivisionRing F] (n : ℕ) :
    OppositeChamber F n ≃ StrictlyLowerTriangularMatrix F n where
  toFun := oppositeChamberToStrictlyLower
  invFun := strictlyLowerToOppositeChamber
  left_inv := strictlyLowerToOppositeChamber_oppositeChamberToStrictlyLower
  right_inv := oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber

@[simp]
theorem oppositeChamberEquivStrictlyLower_apply {F : Type u} [DivisionRing F] {n : ℕ}
    (C : OppositeChamber F n) :
    oppositeChamberEquivStrictlyLower F n C = oppositeChamberToStrictlyLower C :=
  rfl

@[simp]
theorem oppositeChamberEquivStrictlyLower_symm_apply {F : Type u} [DivisionRing F] {n : ℕ}
    (M : StrictlyLowerTriangularMatrix F n) :
    (oppositeChamberEquivStrictlyLower F n).symm M = strictlyLowerToOppositeChamber M :=
  rfl

/-! ### 3. Cardinality of `OppositeChamber F n` over finite division rings -/

section OppositeChamberCardinality

/-- Index set `Σ i : Fin n, Fin i.val` of strictly lower-triangular matrix positions
(`\label{thm:stb-opposite-chamber-bijection}`). -/
abbrev StrictlyLowerIndex (n : ℕ) : Type :=
  Σ i : Fin n, Fin i.val

theorem card_strictlyLowerIndex (n : ℕ) :
    Fintype.card (StrictlyLowerIndex n) = n * (n - 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id]

/-- Equivalence between `StrictlyLowerTriangularMatrix F n` and functions
`StrictlyLowerIndex n → F` (`\label{thm:stb-opposite-chamber-bijection}`). -/
noncomputable def strictlyLowerEquivFun (F : Type u) [Zero F] (n : ℕ) :
    StrictlyLowerTriangularMatrix F n ≃ (StrictlyLowerIndex n → F) where
  toFun M idx := M.1 idx.1 ⟨idx.2.val, Nat.lt_trans idx.2.isLt idx.1.isLt⟩
  invFun f :=
    ⟨fun i j ↦ if h : j.val < i.val then f ⟨i, ⟨j.val, h⟩⟩ else 0,
      fun i j hij ↦ dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hij)⟩
  left_inv M := by
    ext i j
    by_cases h : j.val < i.val
    · simp [h]
    · have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt h)
      simp only [h, ↓reduceDIte]
      exact (M.2 i j hij).symm
  right_inv f := by
    funext ⟨i, ⟨j, hj⟩⟩
    simp [hj]

/-- Exact cardinality `|StrictlyLowerTriangularMatrix F n| = |F| ^ (n * (n - 1) / 2)`
(`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem card_strictlyLowerTriangularMatrix (F : Type u) [Zero F] [Fintype F] (n : ℕ) :
    Fintype.card (StrictlyLowerTriangularMatrix F n) =
      (Fintype.card F) ^ (n * (n - 1) / 2) := by
  rw [Fintype.card_congr (strictlyLowerEquivFun F n), Fintype.card_fun, card_strictlyLowerIndex]

/-- Exact Bruhat cell cardinality `|OppositeChamber F n| = |F| ^ (n * (n - 1) / 2)` over any
finite division ring `F` (`\label{thm:stb-opposite-chamber-bijection}`). -/
theorem card_oppositeChamber (F : Type u) [DivisionRing F] [Fintype F] (n : ℕ) :
    Fintype.card (OppositeChamber F n) = (Fintype.card F) ^ (n * (n - 1) / 2) := by
  rw [Fintype.card_congr (oppositeChamberEquivStrictlyLower F n),
    card_strictlyLowerTriangularMatrix]

end OppositeChamberCardinality

/-! ### 4. Finite-field counts, concrete witnesses, and parabolic sharpness counterexample -/

section ConcreteOppositeWitnesses

/-- Explicit cardinality verification `|Opp_2(𝔽_2)| = 2`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem card_oppositeChamber_zmod2_two :
    Fintype.card (OppositeChamber (ZMod 2) 2) = 2 := by
  rw [card_oppositeChamber, ZMod.card 2]
  norm_num

/-- Explicit cardinality verification `|Opp_3(𝔽_2)| = 8`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem card_oppositeChamber_zmod2_three :
    Fintype.card (OppositeChamber (ZMod 2) 3) = 8 := by
  rw [card_oppositeChamber, ZMod.card 2]
  norm_num

/-- Nonzero strictly lower-triangular `3 × 3` matrix over `ℚ`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def ratStrictlyLowerSubdiag3 : StrictlyLowerTriangularMatrix ℚ 3 :=
  ⟨fun i j ↦ if j < i then 1 else 0, fun _ _ hij ↦ by simp [not_lt_of_ge hij]⟩

/-- Nonzero strictly lower-triangular `3 × 3` matrix over `ZMod 2`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def zmod2StrictlyLowerSubdiag3 : StrictlyLowerTriangularMatrix (ZMod 2) 3 :=
  ⟨fun i j ↦ if j < i then 1 else 0, fun _ _ hij ↦ by simp [not_lt_of_ge hij]⟩

/-- First concrete witness for `unitriangularBasis` (`ℚ^3`)
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratSubdiagBasis3 : Module.Basis (Fin 3) ℚ (Fin 3 → ℚ) :=
  unitriangularBasis ratStrictlyLowerSubdiag3

/-- Second concrete witness for `unitriangularBasis` (`(ZMod 2)^3`)
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2SubdiagBasis3 : Module.Basis (Fin 3) (ZMod 2) (Fin 3 → ZMod 2) :=
  unitriangularBasis zmod2StrictlyLowerSubdiag3

/-- First witness for `strictlyLowerToOppositeChamber` in `ℚ^3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratSubdiagOppositeChamber3 : OppositeChamber ℚ 3 :=
  strictlyLowerToOppositeChamber ratStrictlyLowerSubdiag3

/-- Second witness for `strictlyLowerToOppositeChamber` in `(ZMod 2)^3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2SubdiagOppositeChamber3 : OppositeChamber (ZMod 2) 3 :=
  strictlyLowerToOppositeChamber zmod2StrictlyLowerSubdiag3

/-- Zero-matrix coordinate opposite chamber in `ℚ^3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratCoordOppositeChamber3 : OppositeChamber ℚ 3 :=
  strictlyLowerToOppositeChamber (StrictlyLowerTriangularMatrix.zero ℚ 3)

/-- Zero-matrix coordinate opposite chamber in `(ZMod 2)^3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2CoordOppositeChamber3 : OppositeChamber (ZMod 2) 3 :=
  strictlyLowerToOppositeChamber (StrictlyLowerTriangularMatrix.zero (ZMod 2) 3)

theorem ratSubdiagOppositeChamber3_ne_coord :
    ratSubdiagOppositeChamber3 ≠ ratCoordOppositeChamber3 := by
  intro h
  have hm := congrArg (oppositeChamberEquivStrictlyLower ℚ 3) h
  rw [ratSubdiagOppositeChamber3, ratCoordOppositeChamber3,
    oppositeChamberEquivStrictlyLower_apply, oppositeChamberEquivStrictlyLower_apply,
    oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber,
    oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber] at hm
  have h10 : ratStrictlyLowerSubdiag3.1 1 0 = (StrictlyLowerTriangularMatrix.zero ℚ 3).1 1 0 :=
    congrFun (congrFun (congrArg Subtype.val hm) 1) 0
  simp [ratStrictlyLowerSubdiag3] at h10

/-- Witness 1 for `tailCoordProj`, `tailIndicator`, `oppositeTailLinearEquiv`, and
`oppositePivotVec` (`ℚ^3`) (`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratSubdiagPivotVec3 : Fin 3 → ℚ :=
  oppositePivotVec ratSubdiagOppositeChamber3 ⟨2, by omega⟩ (by decide)

/-- Witness 2 for `tailCoordProj`, `tailIndicator`, `oppositeTailLinearEquiv`, and
`oppositePivotVec` (`(ZMod 2)^3`) (`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2SubdiagPivotVec3 : Fin 3 → ZMod 2 :=
  oppositePivotVec zmod2SubdiagOppositeChamber3 ⟨2, by omega⟩ (by decide)

/-- Witness 1 for `tailSubtypeEquivFin` in `Fin 3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def tailSubtypeIndexOne3 : Fin (3 - (1 : Fin 3).val) :=
  tailSubtypeEquivFin (1 : Fin 3) ⟨2, by decide⟩

/-- Witness 2 for `tailSubtypeEquivFin` in `Fin 3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def tailSubtypeIndexTwo3 : Fin (3 - (2 : Fin 3).val) :=
  tailSubtypeEquivFin (2 : Fin 3) ⟨2, by decide⟩

/-- Witness 1 for `StrictlyLowerIndex` and `strictlyLowerEquivFun` (`ℚ^3`)
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratStrictlyLowerCoeffs3 : StrictlyLowerIndex 3 → ℚ :=
  strictlyLowerEquivFun ℚ 3 ratStrictlyLowerSubdiag3

/-- Witness 2 for `StrictlyLowerIndex` and `strictlyLowerEquivFun` (`(ZMod 2)^3`)
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2StrictlyLowerCoeffs3 : StrictlyLowerIndex 3 → ZMod 2 :=
  strictlyLowerEquivFun (ZMod 2) 3 zmod2StrictlyLowerSubdiag3

/-! #### Sharpness counterexample: partial disjointness vs. full chamber opposition in `ℚ^3` -/

/-- The 3-cycle `(0 ↦ 2, 1 ↦ 0, 2 ↦ 1)` in `Perm (Fin 3)`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def parabolicPerm3 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by
    fin_cases i
    · rfl
    · rfl
    · rfl
  right_inv i := by
    fin_cases i
    · rfl
    · rfl
    · rfl

/-- Second permutation witness in `Perm (Fin 3)` for non-vacuity
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
def parabolicPerm3Inv : Equiv.Perm (Fin 3) :=
  parabolicPerm3.symm

/-- Parabolic coordinate chamber `C_par = (span {e_2} < span {e_0, e_2})` in `ℚ^3`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def ratParabolicFlag3 : CompleteFlag ℚ (Fin 3 → ℚ) 3 :=
  basisCompleteFlag (Pi.basisFun ℚ (Fin 3)) parabolicPerm3

/-- Parabolic coordinate chamber over `ZMod 2`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
noncomputable def zmod2ParabolicFlag3 : CompleteFlag (ZMod 2) (Fin 3 → ZMod 2) 3 :=
  basisCompleteFlag (Pi.basisFun (ZMod 2) (Fin 3)) parabolicPerm3Inv

/-- At step `j = 0`, `ratParabolicFlag3` IS disjoint from `U_2 = span {e_0, e_1}`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem disjoint_ratParabolicFlag3_step_zero :
    Disjoint (standardSubspace ℚ 3 2) (ratParabolicFlag3.flag ⟨0, by omega⟩).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro v hvU hvW
  rw [ratParabolicFlag3, basisCompleteFlag_flag_toSubmodule, mem_basisSpanSubspace_iff] at hvW
  ext i
  fin_cases i
  · have hnot : (0 : Fin 3) ∉ (prefixProperFinset parabolicPerm3 ⟨0, by omega⟩).1 := by
      rw [mem_prefixProperFinset_iff]
      decide
    simpa using hvW 0 hnot
  · have hnot : (1 : Fin 3) ∉ (prefixProperFinset parabolicPerm3 ⟨0, by omega⟩).1 := by
      rw [mem_prefixProperFinset_iff]
      decide
    simpa using hvW 1 hnot
  · exact mem_standardSubspace_iff.mp hvU 2 (by omega)

/-- Sharpness counterexample: despite disjointness at `j = 0`, `ratParabolicFlag3` FAILS
`IsOppositeToStandard ℚ 3` because `U_1 ∩ W_1` contains `e_0 ≠ 0` at `j = 1`
(`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem not_isOppositeToStandard_ratParabolicFlag3 :
    ¬ IsOppositeToStandard ℚ 3 ratParabolicFlag3 := by
  intro hopp
  have hd : Disjoint (standardSubspace ℚ 3 1)
      (ratParabolicFlag3.flag ⟨1, by omega⟩).toSubmodule :=
    hopp ⟨1, by omega⟩
  rw [Submodule.disjoint_def] at hd
  let e0 : Fin 3 → ℚ := Pi.single 0 (1 : ℚ)
  have he0_U : e0 ∈ standardSubspace ℚ 3 1 := by
    rw [mem_standardSubspace_iff]
    intro i hi
    have hne : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      omega
    exact Pi.single_eq_of_ne (M := fun _ : Fin 3 ↦ ℚ) hne (1 : ℚ)
  have he0_W : e0 ∈ (ratParabolicFlag3.flag ⟨1, by omega⟩).toSubmodule := by
    rw [ratParabolicFlag3, basisCompleteFlag_flag_toSubmodule]
    have he0_b : e0 = Pi.basisFun ℚ (Fin 3) 0 := (Pi.basisFun_apply ℚ (Fin 3) 0).symm
    rw [he0_b, self_mem_basisSpanSubspace_iff, mem_prefixProperFinset_iff]
    decide
  have he0_zero : e0 = 0 := hd e0 he0_U he0_W
  have h10 : (1 : ℚ) = 0 := by
    simpa [e0] using congrFun he0_zero 0
  exact one_ne_zero h10

/-- Verification of the concrete unitriangular basis, pivot vector, tail-index, and coefficient
witnesses over `ℚ` and `ZMod 2` (`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem concrete_opposite_witnesses_props :
    ratSubdiagBasis3 2 2 = 1 ∧
      zmod2SubdiagBasis3 2 2 = 1 ∧
      zmod2SubdiagOppositeChamber3 ≠ zmod2CoordOppositeChamber3 ∧
      ratSubdiagPivotVec3 2 = 1 ∧
      zmod2SubdiagPivotVec3 2 = 1 ∧
      tailSubtypeIndexOne3.val = 1 ∧
      tailSubtypeIndexTwo3.val = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [ratSubdiagBasis3, unitriangularBasis_apply, unitriangularVec_self]
  · rw [zmod2SubdiagBasis3, unitriangularBasis_apply, unitriangularVec_self]
  · intro h
    have hm := congrArg (oppositeChamberEquivStrictlyLower (ZMod 2) 3) h
    rw [zmod2SubdiagOppositeChamber3, zmod2CoordOppositeChamber3,
      oppositeChamberEquivStrictlyLower_apply, oppositeChamberEquivStrictlyLower_apply,
      oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber,
      oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber] at hm
    have h10 :
        zmod2StrictlyLowerSubdiag3.1 1 0 =
          (StrictlyLowerTriangularMatrix.zero (ZMod 2) 3).1 1 0 :=
      congrFun (congrFun (congrArg Subtype.val hm) 1) 0
    simp [zmod2StrictlyLowerSubdiag3] at h10
  · exact oppositePivotVec_self ratSubdiagOppositeChamber3 ⟨2, by omega⟩ (by decide)
  · exact oppositePivotVec_self zmod2SubdiagOppositeChamber3 ⟨2, by omega⟩ (by decide)

/-- Verification of the strictly lower-triangular coefficient and `ZMod 2` parabolic flag
witnesses (`\label{prop:stb-opposite-concrete-witnesses}`). -/
theorem concrete_strictlyLowerCoeffs_and_parabolic_props :
    ratStrictlyLowerCoeffs3 ⟨1, ⟨0, by decide⟩⟩ = 1 ∧
      zmod2StrictlyLowerCoeffs3 ⟨1, ⟨0, by decide⟩⟩ = 1 ∧
      Module.finrank (ZMod 2) (zmod2ParabolicFlag3.flag ⟨0, by omega⟩).toSubmodule = 1 :=
  ⟨rfl, rfl, zmod2ParabolicFlag3.finrank_flag _⟩

end ConcreteOppositeWitnesses

end NumberTheory.KTheory.SolomonTitsBuilding
