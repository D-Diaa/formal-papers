module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite
/-! # Rank-3 Torsion Fontaine–Laffaille Modules and Contravariant Cartier Duality
Torsion filtered `φ`-modules, automatic strictness, abelian closure (Fontaine–Laffaille 1982,
Thm. 3.3), internal contravariant Cartier duality over `ZMod (ℓ ^ k)`, Artinian deformations,
and standalone rank-`3` Hodge–Tate weight windows at `ℓ ≥ 5`. -/
@[expose] public section
namespace NumberTheory.GaloisDeformation.FilteredModDual3
/-! ### 1. Admissible Rank-3 Weight Windows, Sharpness at `ℓ ≥ 5`, and Dual Weights -/
/-- Strict monotonicity `w 0 < w 1 < w 2` of a rank-`3` Hodge–Tate weight triple. -/
def IsStrictlyIncreasing3 (w : Fin 3 → ℤ) : Prop := w 0 < w 1 ∧ w 1 < w 2
/-- Additive containment `a ≤ w 0` and `w 2 + 2 ≤ a + l` inside `[a, a + l - 2]`. -/
def InFLRange (l : ℕ) (a : ℤ) (w : Fin 3 → ℤ) : Prop := a ≤ w 0 ∧ w 2 + 2 ≤ a + (l : ℤ)
/-- Admissibility of a prime `l ≥ 5` and strictly increasing triple `w` in `[a, a + l - 2]`. -/
def IsAdmissibleFLWindow (l : ℕ) (a : ℤ) (w : Fin 3 → ℤ) : Prop := Nat.Prime l ∧ 5 ≤ l ∧
  IsStrictlyIncreasing3 w ∧ InFLRange l a w
/-- Standard consecutive rank-`3` weight triple `(0, 1, 2)` at `ℓ = 5`. -/
def weightsStdFive : Fin 3 → ℤ := ![0, 1, 2]
/-- Symmetric progression rank-`3` weight triple `(0, 2, 4)` at `ℓ = 7`. -/
def weightsQuadSeven : Fin 3 → ℤ := ![0, 2, 4]
theorem four_le_of_inFLRange {l : ℕ} {a : ℤ} {w : Fin 3 → ℤ} (hw : IsStrictlyIncreasing3 w) (hr :
  InFLRange l a w) : 4 ≤ l := by
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro hw hr
  omega
theorem five_le_of_prime_inFLRange {l : ℕ} {a : ℤ} {w : Fin 3 → ℤ} (hp : Nat.Prime l) (hw :
  IsStrictlyIncreasing3 w) (hr : InFLRange l a w) : 5 ≤ l := Nat.lt_iff_add_one_le.mp
  (lt_of_le_of_ne (four_le_of_inFLRange hw hr) fun h4 ↦ absurd (h4 ▸ hp) (by decide))
theorem isAdmissibleFLWindow_of_prime_inFLRange {l : ℕ} {a : ℤ} {w : Fin 3 → ℤ} (hp : Nat.Prime l)
  (hw : IsStrictlyIncreasing3 w) (hr : InFLRange l a w) : IsAdmissibleFLWindow l a w := ⟨hp,
  five_le_of_prime_inFLRange hp hw hr, hw, hr⟩
theorem not_isAdmissibleFLWindow_two (a : ℤ) (w : Fin 3 → ℤ) : ¬ IsAdmissibleFLWindow 2 a w := fun h
  ↦ absurd (four_le_of_inFLRange h.2.2.1 h.2.2.2) (by decide)
theorem not_isAdmissibleFLWindow_three (a : ℤ) (w : Fin 3 → ℤ) : ¬ IsAdmissibleFLWindow 3 a w := fun
  h ↦ absurd (four_le_of_inFLRange h.2.2.1 h.2.2.2) (by decide)
theorem not_inFLRange_of_critical_boundary {l : ℕ} {a : ℤ} {w : Fin 3 → ℤ}
    (hcrit : w 2 + 1 = a + (l : ℤ)) : ¬ InFLRange l a w := fun ⟨_, hb⟩ ↦ by omega
/-- Tate-twisted dual Hodge–Tate weight triple `(c - w 2, c - w 1, c - w 0)`. -/
def dualWeights3 (c : ℤ) (w : Fin 3 → ℤ) : Fin 3 → ℤ := fun s ↦ c - w (Fin.rev s)
@[scoped simp] theorem dualWeights3_apply (c : ℤ) (w : Fin 3 → ℤ) (s : Fin 3) : dualWeights3 c w s =
  c - w (Fin.rev s) := rfl
@[scoped simp] theorem dualWeights3_dualWeights3 (c : ℤ) (w : Fin 3 → ℤ) :
    dualWeights3 c (dualWeights3 c w) = w := funext fun s ↦ by simp [Fin.rev_rev]
private theorem rev3_vals :
    Fin.rev (0 : Fin 3) = 2 ∧ Fin.rev (1 : Fin 3) = 1 ∧ Fin.rev (2 : Fin 3) = 0 := by decide
private theorem isStrictlyIncreasing3_dualWeights3 (c : ℤ) {w : Fin 3 → ℤ} (hw :
  IsStrictlyIncreasing3 w) : IsStrictlyIncreasing3 (dualWeights3 c w) := by
  obtain ⟨⟨_, _⟩, hr0, hr1, hr2⟩ := And.intro hw rev3_vals
  simp only [IsStrictlyIncreasing3, dualWeights3_apply, hr0, hr1, hr2]
  omega
theorem isAdmissibleFLWindow_dualWeights3_shift (c : ℤ) {l : ℕ} {a : ℤ} {w : Fin 3 → ℤ} (h :
  IsAdmissibleFLWindow l a w) : IsAdmissibleFLWindow l (c + 2 - a - (l : ℤ)) (dualWeights3 c w) :=
  ⟨h.1, h.2.1, isStrictlyIncreasing3_dualWeights3 c h.2.2.1, by
    obtain ⟨⟨_, _⟩, hr0, _, hr2⟩ := And.intro h.2.2.2 rev3_vals
    simp only [InFLRange, dualWeights3_apply, hr0, hr2]
    omega⟩
theorem isAdmissibleFLWindow_dualWeights3_zero {l : ℕ} {a c : ℤ} {w : Fin 3 → ℤ} (h :
  IsAdmissibleFLWindow l a w) (hc_low : w 2 ≤ c) (hc_high : c + 2 ≤ w 0 + (l : ℤ)) :
  IsAdmissibleFLWindow l 0 (dualWeights3 c w) := ⟨h.1, h.2.1, isStrictlyIncreasing3_dualWeights3 c
  h.2.2.1, by
    obtain ⟨hr0, _, hr2⟩ := rev3_vals
    simp only [InFLRange, dualWeights3_apply, hr0, hr2]
    omega⟩
/-- Symmetric progression condition `w 0 + w 2 = 2 * w 1` for conjugate-self-dual weights. -/
def IsConjSelfDualWeights3 (w : Fin 3 → ℤ) : Prop := w 0 + w 2 = 2 * w 1
theorem exists_twist_dualWeights3_eq_self_iff (w : Fin 3 → ℤ) : (∃ c : ℤ, dualWeights3 c w = w) ↔
  IsConjSelfDualWeights3 w := by
  obtain ⟨hr0, hr1, hr2⟩ := rev3_vals
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hsym ↦ ⟨w 0 + w 2, funext fun s ↦ ?_⟩⟩
  · have h0 : c - w 2 = w 0 := by simpa [hr0] using congrFun hc 0
    have h1 : c - w 1 = w 1 := by simpa [hr1] using congrFun hc 1
    exact (by omega : w 0 + w 2 = 2 * w 1)
  · have hs : w 0 + w 2 = 2 * w 1 := hsym
    fin_cases s
    · simp [hr0]
    · simpa [hr1] using (by omega : w 0 + w 2 - w 1 = w 1)
    · simp [hr2]
theorem weightsStdFive_admissible : IsStrictlyIncreasing3 weightsStdFive ∧ InFLRange 5 0
  weightsStdFive ∧ IsAdmissibleFLWindow 5 0 weightsStdFive ∧ IsConjSelfDualWeights3 weightsStdFive
  := by
  unfold IsAdmissibleFLWindow IsStrictlyIncreasing3 InFLRange IsConjSelfDualWeights3 weightsStdFive
  decide
theorem weightsQuadSeven_admissible : IsStrictlyIncreasing3 weightsQuadSeven ∧ InFLRange 7 0
  weightsQuadSeven ∧ IsAdmissibleFLWindow 7 0 weightsQuadSeven ∧ IsConjSelfDualWeights3
  weightsQuadSeven := by
  unfold IsAdmissibleFLWindow IsStrictlyIncreasing3 InFLRange IsConjSelfDualWeights3
    weightsQuadSeven
  decide
/-! ### 2. Window-Indexed Torsion Filtered `φ`-Modules and Presentation `M̃ ≃ₗ M` -/
private theorem bijective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β] {f : α →
  β} (hsurj : Function.Surjective f) (hcard : Nat.card α = Nat.card β) : Function.Bijective f :=
  let _hA := Fintype.ofFinite α
  let _hB := Fintype.ofFinite β
  let e : α ≃ β := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)
  ⟨(Finite.injective_iff_surjective_of_equiv e).mpr hsurj, hsurj⟩
private theorem bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β] {f : α → β}
  (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) : Function.Bijective f :=
  let _hA := Fintype.ofFinite α
  let _hB := Fintype.ofFinite β
  let e : α ≃ β := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)
  ⟨hinj, (Finite.injective_iff_surjective_of_equiv e).mp hinj⟩
/-- Totalized nonnegative integer power `r ^ z`, equal to `0` for `z < 0`. -/
def nonnegIntPow {R : Type*} [Semiring R] (r : R) : ℤ → R
  | Int.ofNat m => r ^ m
  | Int.negSucc _ => 0
@[scoped simp] theorem nonnegIntPow_natCast {R : Type*} [Semiring R] (r : R) (m : ℕ) : nonnegIntPow
  r (m : ℤ) = r ^ m := rfl
@[scoped simp] theorem nonnegIntPow_zero {R : Type*} [Semiring R] (r : R) : nonnegIntPow r 0 = 1 :=
  pow_zero r
private theorem nonnegIntPow_neg_of_lt {R : Type*} [Semiring R] (r : R) {z : ℤ} (hz : z < 0) :
  nonnegIntPow r z = 0 := by
  cases z with
  | ofNat m => exact absurd hz (not_lt.mpr (Int.natCast_nonneg m))
  | negSucc _ => rfl
private theorem nonnegIntPow_add_one_of_nonneg {R : Type*} [CommSemiring R] (r : R) {z : ℤ} (hz : 0
  ≤ z) : nonnegIntPow r (z + 1) = r * nonnegIntPow r z := by
  cases z with
  | ofNat m =>
    change nonnegIntPow r ((m + 1 : ℕ) : ℤ) = r * (r ^ m)
    rw [nonnegIntPow_natCast, pow_succ, mul_comm]
  | negSucc m => exact absurd hz (not_le.mpr (Int.negSucc_lt_zero m))
/-- Torsion filtered `φ`-module data on an `R`-module `M` indexed over `Fin (n + 1)`. -/
structure FilteredPhiModule (R : Type*) [CommRing R] (n : ℕ) (M : Type*) [AddCommGroup M] [Module R
    M] where
  /-- Hodge filtration submodules `Fil^k M ≤ M` for `k : Fin (n + 1)`. -/
  fil : Fin (n + 1) → Submodule R M
  /-- Divided Frobenius `R`-linear maps `φ_k : Fil^k M →ₗ[R] M`. -/
  phiStep : ∀ k : Fin (n + 1), fil k →ₗ[R] M
section
variable {R : Type*} [CommRing R] {n : ℕ} {M N P M' M'' M₁ M₂ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
/-- Pullback of `D.fil j.succ` inside `D.fil j.castSucc`, defining `gr^j M` for `j : Fin n`. -/
def gradedSubmodule (D : FilteredPhiModule R n M) (j : Fin n) : Submodule R (D.fil j.castSucc) :=
  (D.fil j.succ).comap (D.fil j.castSucc).subtype
/-- Decreasing Hodge filtration condition `∀ j : Fin n, Fil^{j+1} M ≤ Fil^j M`. -/
def IsDecreasingFil (D : FilteredPhiModule R n M) : Prop := ∀ j : Fin n, D.fil j.succ ≤ D.fil
  j.castSucc
/-- Exhaustive Hodge filtration condition `Fil^0 M = ⊤`. -/
def IsExhaustiveFil (D : FilteredPhiModule R n M) : Prop := D.fil 0 = ⊤
/-- Divided Frobenius compatibility `φ_j|_{Fil^{j+1}} = l • φ_{j+1}`. -/
def IsDividedFrobCompatible (l : ℕ) (D : FilteredPhiModule R n M) : Prop := ∀ (j : Fin n) (x : D.fil
  j.succ) (hx0 : x.1 ∈ D.fil j.castSucc), D.phiStep j.castSucc ⟨x.1, hx0⟩ = (l : R) • D.phiStep
  j.succ x
/-- Summed divided Frobenius map `Φ_M : (∏_{k=0}^n Fil^k M) →ₗ[R] M`. -/
def windowSumPhi (D : FilteredPhiModule R n M) : (∀ k : Fin (n + 1), D.fil k) →ₗ[R] M := ∑ k : Fin
  (n + 1), (D.phiStep k).comp (LinearMap.proj k)
/-- Fontaine–Laffaille strong divisibility condition `LinearMap.range (windowSumPhi D) = ⊤`. -/
def IsStronglyDivisible (D : FilteredPhiModule R n M) : Prop := LinearMap.range (windowSumPhi D) = ⊤
/-- Full Fontaine–Laffaille admissibility on `Fin (n + 1)` at scalar `l`. -/
def IsAdmissibleFLModule (l : ℕ) (D : FilteredPhiModule R n M) : Prop := IsDecreasingFil D ∧
  IsExhaustiveFil D ∧ IsDividedFrobCompatible l D ∧ IsStronglyDivisible D
theorem fil_antitone {D : FilteredPhiModule R n M} (hdec : IsDecreasingFil D) {p q : Fin (n + 1)}
  (hpq : p ≤ q) : D.fil q ≤ D.fil p := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  induction d generalizing q with
  | zero => exact (Fin.ext hd : q = p) ▸ le_rfl
  | succ d ih =>
    let j : Fin n := ⟨p.1 + d, Nat.lt_of_succ_lt_succ (lt_of_eq_of_lt hd.symm q.2)⟩
    rw [show q = j.succ from Fin.ext hd]
    exact le_trans (hdec j) (ih (Nat.le_add_right p.1 d) rfl)
@[scoped simp] theorem windowSumPhi_single (D : FilteredPhiModule R n M) (k : Fin (n + 1)) (x :
  D.fil k) : windowSumPhi D (Pi.single (M := fun s ↦ ↥(D.fil s)) k x) = D.phiStep k x := by
  rw [windowSumPhi, LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp
  · exact fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk
theorem natCard_fil_eq_prod_graded {D : FilteredPhiModule R n M} (hdec : IsDecreasingFil
  D) (hexh : IsExhaustiveFil D) : Nat.card (D.fil (Fin.last n)) * (∏ j : Fin n, Nat.card (D.fil
  j.castSucc ⧸ gradedSubmodule D j)) = Nat.card M := by
  have hstep : ∀ j : Fin n, Nat.card (D.fil j.castSucc) = Nat.card (D.fil j.succ) * Nat.card (D.fil
    j.castSucc ⧸ gradedSubmodule D j) := fun j ↦ by
    let e : D.fil j.succ ≃ gradedSubmodule D j := ⟨fun x ↦ ⟨⟨x.1, hdec j x.2⟩, x.2⟩, fun y ↦ ⟨y.1.1,
      y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Submodule.card_eq_card_quotient_mul_card (gradedSubmodule D j), Nat.card_congr e]
  have htel : ∀ (m : ℕ) (hm : m ≤ n), Nat.card (D.fil 0) = Nat.card (D.fil ⟨m, Nat.lt_succ_of_le
    hm⟩) * ∏ j : Fin m, Nat.card (D.fil (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin n).castSucc ⧸
    gradedSubmodule D ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ by simp
    | succ m ih =>
      intro hm1
      rw [ih (Nat.le_of_succ_le hm1), Fin.prod_univ_castSucc]
      change (Nat.card (D.fil (⟨m, hm1⟩ : Fin n).castSucc)) * _ = _
      rw [hstep ⟨m, hm1⟩, show (⟨m, hm1⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm1⟩ from rfl]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  exact ((hexh ▸ Nat.card_congr Submodule.topEquiv.toEquiv) ▸ htel n (le_refl n)).symm
/-- Presentation relation map `Δ_M` defined via `Fin.lastCases` minus `Fin.cases`. -/
def windowRelMap (l : ℕ) (D : FilteredPhiModule R n M) (hdec : IsDecreasingFil D) : (∀ j : Fin n,
  D.fil j.succ) →ₗ[R] (∀ k : Fin (n + 1), D.fil k) := LinearMap.pi fun k ↦ Fin.lastCases (motive :=
  fun s ↦ (∀ j : Fin n, D.fil j.succ) →ₗ[R] D.fil s) 0 (fun j ↦ (Submodule.inclusion (hdec j)).comp
  (LinearMap.proj j)) k - Fin.cases (motive := fun s ↦ (∀ j : Fin n, D.fil j.succ) →ₗ[R] D.fil s) 0
  (fun j ↦ (l : R) • LinearMap.proj j) k
theorem windowRelMap_injective (l : ℕ) (D : FilteredPhiModule R n M) (hdec : IsDecreasingFil D) :
  Function.Injective (windowRelMap l D hdec) := by
  have hcoe : ∀ (z : ∀ j : Fin n, D.fil j.succ) (j : Fin n), (windowRelMap l D hdec z j.castSucc).1
    = (z j).1 - ((Fin.cases (motive := fun s ↦ (∀ t : Fin n, D.fil t.succ) →ₗ[R] D.fil s)
          0 (fun t ↦ (l : R) • LinearMap.proj t) j.castSucc z) : M) := by simp [windowRelMap]
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have hcoord : ∀ (m : ℕ) (hm : m < n), z ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      have hz0 := congrArg (fun w ↦ (w (⟨0, hm⟩ : Fin n).castSucc).1) hz
      rw [hcoe, show (⟨0, hm⟩ : Fin n).castSucc = 0 from rfl, Fin.cases_zero] at hz0
      exact Subtype.ext (by simpa using hz0)
    | succ m ih =>
      intro hm1
      let jP : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
      have hzk := congrArg (fun w ↦ (w (⟨m + 1, hm1⟩ : Fin n).castSucc).1) hz
      rw [hcoe, show (⟨m + 1, hm1⟩ : Fin n).castSucc = jP.succ from rfl, Fin.cases_succ] at hzk
      exact Subtype.ext (by simpa [jP, ih (Nat.lt_of_succ_lt hm1)] using hzk)
  exact funext fun ⟨m, hm⟩ ↦ hcoord m hm
theorem range_windowRelMap_le_ker_windowSumPhi {l : ℕ} {D : FilteredPhiModule R n M} (hdec :
  IsDecreasingFil D) (hcomp : IsDividedFrobCompatible l D) : LinearMap.range (windowRelMap l D hdec)
  ≤ LinearMap.ker (windowSumPhi D) := by
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker, windowSumPhi, windowRelMap]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
    LinearMap.sub_apply, map_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, LinearMap.zero_apply, map_zero, add_zero,
    Fin.sum_univ_succ, Fin.cases_zero, LinearMap.zero_apply, map_zero, zero_add, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.lastCases_castSucc, Fin.cases_succ]
  change D.phiStep j.castSucc ⟨(z j).1, hdec j (z j).2⟩ = D.phiStep j.succ ((l : R) • z j)
  rw [map_smul, hcomp j (z j) (hdec j (z j).2)]
private theorem natCard_quotient_windowRelMap_eq [Finite M] (l : ℕ) (D : FilteredPhiModule R n M)
  (hdec : IsDecreasingFil D) : Nat.card ((∀ k : Fin (n + 1), D.fil k) ⧸ LinearMap.range
  (windowRelMap l D hdec)) = Nat.card (D.fil 0) := by
  have hlag := Submodule.card_eq_card_quotient_mul_card (LinearMap.range (windowRelMap l D hdec))
  have hcardQ := (Nat.card_congr (LinearEquiv.ofInjective _ (windowRelMap_injective l D
    hdec)).toEquiv).symm
  rw [Nat.card_pi, Fin.prod_univ_succ, mul_comm, ← Nat.card_pi, hcardQ] at hlag
  exact (Nat.mul_left_cancel Nat.card_pos hlag).symm
theorem tildePhiLift_bijective [Finite M] (l : ℕ) (D : FilteredPhiModule R n M) (hD :
  IsAdmissibleFLModule l D) : Function.Bijective (Submodule.liftQ (LinearMap.range (windowRelMap l D
  hD.1)) (windowSumPhi D) (range_windowRelMap_le_ker_windowSumPhi hD.1 hD.2.2.1)) := by
  have _hfinQ := Finite.of_surjective _ (Submodule.mkQ_surjective (LinearMap.range (windowRelMap l D
    hD.1)))
  refine bijective_of_surjective_of_natCard_eq
    (fun y ↦ let ⟨u, hu⟩ := LinearMap.range_eq_top.mp hD.2.2.2 y
      ⟨Submodule.Quotient.mk u, hu⟩) ?_
  rw [natCard_quotient_windowRelMap_eq l D hD.1, hD.2.1]
  exact Nat.card_congr Submodule.topEquiv.toEquiv
/-- Fontaine–Laffaille presentation isomorphism `M̃ ≃ₗ[R] M`. -/
noncomputable def tildePhiEquiv [Finite M] (l : ℕ) (D : FilteredPhiModule R n M) (hD :
  IsAdmissibleFLModule l D) : ((∀ k : Fin (n + 1), D.fil k) ⧸ LinearMap.range (windowRelMap l D
  hD.1)) ≃ₗ[R] M := LinearEquiv.ofBijective _ (tildePhiLift_bijective l D hD)
@[scoped simp] theorem tildePhiEquiv_mk_eq_windowSumPhi [Finite M] (l : ℕ) (D : FilteredPhiModule R
  n M) (hD : IsAdmissibleFLModule l D) (u : ∀ k : Fin (n + 1), D.fil k) : tildePhiEquiv l D hD
  (Submodule.Quotient.mk u) = windowSumPhi D u := rfl
theorem ker_windowSumPhi_eq_range_windowRelMap [Finite M] (l : ℕ) (D : FilteredPhiModule R n M) (hD
  : IsAdmissibleFLModule l D) : LinearMap.ker (windowSumPhi D) = LinearMap.range (windowRelMap l D
  hD.1) := le_antisymm (fun u (hu : tildePhiEquiv l D hD (Submodule.Quotient.mk u) = 0) ↦
  (Submodule.Quotient.mk_eq_zero _).mp ((tildePhiEquiv l D hD).injective (by simpa using hu)))
  (range_windowRelMap_le_ker_windowSumPhi hD.1 hD.2.2.1)
/-! ### 3. Morphisms, Automatic Strictness, Kernels, Cokernels, and Products (Theorem 3.3) -/
/-- Compatibility predicate making `f : M →ₗ[R] N` a morphism of filtered `φ`-modules. -/
def IsFilteredPhiHom (DM : FilteredPhiModule R n M) (DN : FilteredPhiModule R n N) (f : M →ₗ[R] N) :
  Prop := (∀ (k : Fin (n + 1)) (x : DM.fil k), f x.1 ∈ DN.fil k) ∧ ∀ (k : Fin (n + 1)) (x : DM.fil
  k) (hxN : f x.1 ∈ DN.fil k), f (DM.phiStep k x) = DN.phiStep k ⟨f x.1, hxN⟩
/-- Strictness `f(Fil^k M) = Fil^k N ⊓ range(f)` for all `k : Fin (n + 1)`. -/
def IsStrictFilteredHom (DM : FilteredPhiModule R n M) (DN : FilteredPhiModule R n N) (f : M →ₗ[R]
  N) : Prop := ∀ k : Fin (n + 1), Submodule.map f (DM.fil k) = DN.fil k ⊓ LinearMap.range f
theorem isFilteredPhiHom_id (D : FilteredPhiModule R n M) : IsFilteredPhiHom D D LinearMap.id ∧
  IsStrictFilteredHom D D LinearMap.id :=
  ⟨⟨fun _ x ↦ x.2, fun _ _ _ ↦ rfl⟩, fun _ ↦ by simp [LinearMap.range_id]⟩
theorem isFilteredPhiHom_comp {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} {DP :
  FilteredPhiModule R n P} {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsFilteredPhiHom DN DP g) (hf :
  IsFilteredPhiHom DM DN f) : IsFilteredPhiHom DM DP (g.comp f) := ⟨fun k x ↦ hg.1 k ⟨f x.1, hf.1 k
  x⟩, fun k x hxP ↦ by
    rw [LinearMap.comp_apply, hf.2 k x (hf.1 k x), hg.2 k ⟨f x.1, hf.1 k x⟩ hxP]
    rfl⟩
private def mapFil0 {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (g : M →ₗ[R] N)
  (hg : ∀ (s : Fin (n + 1)) (x : DM.fil s), g x.1 ∈ DN.fil s) : (∀ s : Fin (n + 1), DM.fil s) →ₗ[R]
  (∀ s : Fin (n + 1), DN.fil s) := LinearMap.pi fun s ↦ LinearMap.codRestrict (DN.fil s) (g.comp
  ((DM.fil s).subtype.comp (LinearMap.proj s))) (fun u ↦ hg s (u s))
private def mapFil1 {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (g : M →ₗ[R] N)
  (hg : ∀ (s : Fin (n + 1)) (x : DM.fil s), g x.1 ∈ DN.fil s) : (∀ j : Fin n, DM.fil j.succ) →ₗ[R]
  (∀ j : Fin n, DN.fil j.succ) := LinearMap.pi fun j ↦ LinearMap.codRestrict (DN.fil j.succ) (g.comp
  ((DM.fil j.succ).subtype.comp (LinearMap.proj j))) (fun z ↦ hg j.succ (z j))
private theorem mapFil0_windowRelMap (l : ℕ) {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule
  R n N} (hM : IsDecreasingFil DM) (hN : IsDecreasingFil DN) (g : M →ₗ[R] N) (hg : ∀ (s : Fin (n +
  1)) (x : DM.fil s), g x.1 ∈ DN.fil s) (z : ∀ j : Fin n, DM.fil j.succ) : mapFil0 g hg
  (windowRelMap l DM hM z) = windowRelMap l DN hN (mapFil1 g hg z) :=
  funext fun s ↦ Subtype.ext (by
    change g (windowRelMap l DM hM z s).1 = (windowRelMap l DN hN (mapFil1 g hg z) s).1
    dsimp only [windowRelMap]
    rw [LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      Submodule.coe_sub, Submodule.coe_sub, map_sub]
    congr 1
    · cases s using Fin.lastCases with
      | last => simp
      | cast _ =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        rfl
    · cases s using Fin.cases with
      | zero => simp
      | succ j => exact map_smul g (l : R) (z j).1)
private theorem submodule_le_of_nilpotent_smul {s : R} {k : ℕ} (hsk : s ^ k = 0) {U V : Submodule R
  N} (hstep : ∀ x ∈ V, ∃ u ∈ U, ∃ v ∈ V, x = u + s • v) : V ≤ U := by
  have hiter : ∀ m : ℕ, ∀ x ∈ V, ∃ u ∈ U, ∃ v ∈ V, x = u + (s ^ m) • v := fun m ↦ by
    induction m with
    | zero => exact fun x hx ↦ ⟨0, U.zero_mem, x, hx, by simp⟩
    | succ m ih =>
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := ih x hx
      obtain ⟨u', hu', v', hv', rfl⟩ := hstep v hv
      exact ⟨u + (s ^ m) • u', U.add_mem hu (U.smul_mem (s ^ m) hu'), v', hv', by
        rw [smul_add, add_assoc, smul_smul, pow_succ]⟩
  exact fun x hx ↦ let ⟨u, hu, _, _, hxu⟩ := hiter k x hx
    by simpa [hsk, hxu] using hu
theorem isStrictFilteredHom_of_admissible [Finite N] {l k : ℕ} (hlk : (l : R) ^ k = 0)
  {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (hM : IsAdmissibleFLModule l DM) (hN
  : IsAdmissibleFLModule l DN) {f : M →ₗ[R] N} (hf : IsFilteredPhiHom DM DN f) : IsStrictFilteredHom
  DM DN f := by
  let I : Submodule R N := LinearMap.range f
  let DC : FilteredPhiModule R n (N ⧸ I) := ⟨fun s ↦ Submodule.map I.mkQ (DN.fil s), fun _ ↦ 0⟩
  have hDC_dec : IsDecreasingFil DC := fun j ↦ Submodule.map_mono (hN.1 j)
  have hmk : ∀ (s : Fin (n + 1)) (x : DN.fil s), I.mkQ x.1 ∈ DC.fil s := fun _ x ↦ ⟨x.1, x.2, rfl⟩
  let f0 := mapFil0 f hf.1
  let pi0 := mapFil0 I.mkQ hmk
  let pi1 := mapFil1 I.mkQ hmk
  let QC := LinearMap.range (windowRelMap l DC hDC_dec)
  let Ksub := LinearMap.range (windowRelMap l DN hN.1) ⊔ LinearMap.range f0
  have hpi0_f0 : ∀ u, pi0 (f0 u) = 0 := fun u ↦ funext fun s ↦ Subtype.ext
    ((Submodule.Quotient.mk_eq_zero I).mpr ⟨(u s).1, rfl⟩)
  let pBar := Submodule.liftQ Ksub (QC.mkQ.comp pi0) (sup_le (fun _ ⟨z, hz⟩ ↦ hz ▸
    (Submodule.Quotient.mk_eq_zero QC).mpr ⟨pi1 z, (mapFil0_windowRelMap l hN.1 hDC_dec _ hmk
    z).symm⟩) (fun _ ⟨u, hu⟩ ↦ hu ▸ by simp [hpi0_f0 u]))
  have hpBar_surj : Function.Surjective pBar := fun q ↦
    let ⟨w, hw⟩ := Submodule.Quotient.mk_surjective QC q
    ⟨Submodule.Quotient.mk (fun s ↦ ⟨(w s).2.choose, (w s).2.choose_spec.1⟩), hw ▸ congrArg QC.mkQ
      (funext fun s ↦ Subtype.ext (w s).2.choose_spec.2)⟩
  have hphi_comm : ∀ u, windowSumPhi DN (f0 u) = f (windowSumPhi DM u) := fun u ↦ by
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (hf.2 s (u s) (hf.1 s (u s))).symm
  have hKsub_eq_ker : Ksub = LinearMap.ker (I.mkQ.comp (windowSumPhi DN)) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hv ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, _, ⟨u, rfl⟩, rfl⟩
      rw [map_add, LinearMap.mem_ker.mp ((ker_windowSumPhi_eq_range_windowRelMap l DN hN).symm ▸
        hv₁), zero_add, hphi_comm u]
      exact ⟨windowSumPhi DM u, rfl⟩
    · obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp hM.2.2.2 m
      have hdiff : v - f0 u ∈ LinearMap.range (windowRelMap l DN hN.1) := by
        rw [← ker_windowSumPhi_eq_range_windowRelMap l DN hN, LinearMap.mem_ker, map_sub, hphi_comm
          u, hm, sub_self]
      exact (show v = (v - f0 u) + f0 u by abel) ▸ Submodule.add_mem_sup hdiff ⟨u, rfl⟩
  have _hfinNI := Finite.of_surjective _ (Submodule.mkQ_surjective I)
  have _hfinK := Finite.of_surjective _ (Submodule.mkQ_surjective Ksub)
  have _hfinQC := Finite.of_surjective _ (Submodule.mkQ_surjective QC)
  have htopC : DC.fil 0 = ⊤ := (congrArg (Submodule.map I.mkQ) hN.2.1).trans ((Submodule.map_top
    I.mkQ).trans (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective I)))
  have hpBar_inj := (bijective_of_surjective_of_natCard_eq hpBar_surj ((hKsub_eq_ker ▸
    Nat.card_congr ((I.mkQ.comp (windowSumPhi DN)).quotKerEquivOfSurjective
    ((Submodule.mkQ_surjective I).comp (LinearMap.range_eq_top.mp hN.2.2.2))).toEquiv).trans
    ((natCard_quotient_windowRelMap_eq l DC hDC_dec).trans (htopC ▸ Nat.card_congr
    Submodule.topEquiv.toEquiv)).symm)).1
  have hdecomp : ∀ (sIdx : Fin (n + 1)), (∀ (j : Fin n), j.castSucc = sIdx → DN.fil j.succ ⊓ I ≤
    Submodule.map f (DM.fil j.succ)) → DN.fil sIdx ⊓ I ≤ Submodule.map f (DM.fil sIdx) := fun sIdx
    hnext ↦ submodule_le_of_nilpotent_smul hlk fun y hy ↦ by
      let v := Pi.single (M := fun s ↦ ↥(DN.fil s)) sIdx ⟨y, hy.1⟩
      have hv_pi0 : pi0 v = 0 := funext fun s ↦ Subtype.ext (by
        by_cases hs : s = sIdx
        · subst hs
          change I.mkQ (Pi.single (M := fun t ↦ ↥(DN.fil t)) s ⟨y, hy.1⟩ s).1 = 0
          rw [Pi.single_eq_same]
          exact (Submodule.Quotient.mk_eq_zero I).mpr hy.2
        · change I.mkQ (Pi.single (M := fun t ↦ ↥(DN.fil t)) sIdx ⟨y, hy.1⟩ s).1 = 0
          rw [Pi.single_eq_of_ne hs, Submodule.coe_zero, map_zero])
      have hv_mem : v ∈ Ksub := (Submodule.Quotient.mk_eq_zero Ksub).mp (hpBar_inj (by
        change QC.mkQ (pi0 v) = pBar 0
        rw [hv_pi0, map_zero, map_zero]))
      rcases Submodule.mem_sup.mp hv_mem with ⟨_, ⟨z, rfl⟩, _, ⟨u, rfl⟩, hv_eq⟩
      have hpi1_zero : pi1 z = 0 := windowRelMap_injective l DC hDC_dec (by
        have hs0 : pi0 (windowRelMap l DN hN.1 z + f0 u) = 0 := by rw [hv_eq, hv_pi0]
        rw [map_add, mapFil0_windowRelMap l hN.1 hDC_dec _ hmk z, hpi0_f0 u, add_zero] at hs0
        simpa [pi1] using hs0)
      have heval : (windowRelMap l DN hN.1 z sIdx).1 + (f0 u sIdx).1 = y := by
        simpa [v, Pi.single_eq_same, Pi.add_apply, Submodule.coe_add] using congrArg (fun w ↦ (w
          sIdx).1) hv_eq
      let uIncl : N := ((Fin.lastCases (motive := fun s ↦ (∀ j : Fin n, DN.fil j.succ) →ₗ[R] DN.fil
        s) 0 (fun j ↦ (Submodule.inclusion (hN.1 j)).comp (LinearMap.proj j)) sIdx z) : N)
      have hu_mem : uIncl ∈ Submodule.map f (DM.fil sIdx) := by
        dsimp only [uIncl]
        cases sIdx using Fin.lastCases with
        | last => simp
        | cast j => simpa using Submodule.map_mono (hM.1 j) (hnext j rfl ⟨(z j).2,
            (Submodule.Quotient.mk_eq_zero I).mp (congrArg (fun w ↦ (w j).1) hpi1_zero)⟩)
      have hfu_mem : (f0 u sIdx).1 ∈ Submodule.map f (DM.fil sIdx) := ⟨(u sIdx).1, (u sIdx).2, rfl⟩
      cases sIdx using Fin.cases with
      | zero =>
        rw [show (windowRelMap l DN hN.1 z 0).1 = uIncl by simp [windowRelMap, uIncl]] at heval
        exact ⟨uIncl + (f0 u 0).1, Submodule.add_mem _ hu_mem hfu_mem, 0, Submodule.zero_mem _,
          by rw [← heval, smul_zero, add_zero]⟩
      | succ jP =>
        rw [show (windowRelMap l DN hN.1 z jP.succ).1 = uIncl - (l : R) • (z jP).1 by
          simp [windowRelMap, uIncl]] at heval
        have hzI := (Submodule.Quotient.mk_eq_zero I).mp (congrArg (fun w ↦ (w jP).1) hpi1_zero)
        refine ⟨uIncl + (f0 u jP.succ).1, Submodule.add_mem _ hu_mem hfu_mem, -(z jP).1, neg_mem ⟨(z
          jP).2, hzI⟩, ?_⟩
        rw [← heval, smul_neg]
        abel
  have hwin : ∀ (r : ℕ) (s : Fin (n + 1)), r + s.1 = n → DN.fil s ⊓ I ≤ Submodule.map f (DM.fil s)
    := fun r ↦ by
    induction r with
    | zero => exact fun s hsum ↦ hdecomp s fun j hj ↦ absurd (congrArg Fin.val hj) (by
        have hj2 := j.2
        rw [Fin.val_castSucc]
        omega)
    | succ r ih => exact fun s hsum ↦ hdecomp s fun j hj ↦ ih j.succ (by
        have hjs : s.1 = j.1 := (congrArg Fin.val hj).symm
        rw [Fin.val_succ]
        omega)
  exact fun kIdx ↦ le_antisymm (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ⟨hf.1 kIdx ⟨x, hx⟩, ⟨x, rfl⟩⟩) (by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ kIdx.2)
    exact hwin r kIdx (by omega))
/-- Induced filtered `φ`-module structure on `LinearMap.ker f`. -/
def kerFLModule {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (f : M →ₗ[R] N) (hf :
    IsFilteredPhiHom DM DN f) : FilteredPhiModule R n (LinearMap.ker f) where
  fil s := (DM.fil s).comap (LinearMap.ker f).subtype
  phiStep s := LinearMap.codRestrict (LinearMap.ker f) ((DM.phiStep s).comp (LinearMap.codRestrict
    (DM.fil s) ((LinearMap.ker f).subtype.comp ((DM.fil s).comap (LinearMap.ker f).subtype).subtype)
    (fun x ↦ x.2))) (fun x ↦ by
      have hfx_mem : f x.1.1 ∈ DN.fil s := x.1.2.symm ▸ (DN.fil s).zero_mem
      exact (hf.2 s ⟨x.1.1, x.2⟩ hfx_mem).trans ((congrArg (DN.phiStep s) (Subtype.ext (x.1.2 : f
        x.1.1 = 0) : (⟨f x.1.1, hfx_mem⟩ : DN.fil s) = 0)).trans (map_zero _)))
theorem isFilteredPhiHom_ker_subtype {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N}
  (f : M →ₗ[R] N) (hf : IsFilteredPhiHom DM DN f) : IsFilteredPhiHom (kerFLModule f hf) DM
  (LinearMap.ker f).subtype := ⟨fun _ x ↦ x.2, fun _ _ _ ↦ rfl⟩
theorem coker_ker_le {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (f : M →ₗ[R] N)
  (hf : IsFilteredPhiHom DM DN f) (hstr : IsStrictFilteredHom DM DN f) (s : Fin (n + 1)) :
  LinearMap.ker (LinearMap.codRestrict (Submodule.map (LinearMap.range f).mkQ (DN.fil s))
  ((LinearMap.range f).mkQ.comp (DN.fil s).subtype) (fun y ↦ ⟨y.1, y.2, rfl⟩)) ≤ LinearMap.ker
  ((LinearMap.range f).mkQ.comp (DN.phiStep s)) := fun y hy ↦ by
  have hy_inf : y.1 ∈ DN.fil s ⊓ LinearMap.range f := ⟨y.2, (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg Subtype.val hy)⟩
  rw [← hstr s] at hy_inf
  rcases hy_inf with ⟨x, hx, hfx⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨DM.phiStep s ⟨x, hx⟩, (hf.2 s ⟨x, hx⟩ (hfx ▸
    y.2)).trans (congrArg (DN.phiStep s) (Subtype.ext hfx))⟩
/-- Induced cokernel filtered `φ`-module structure on `N ⧸ LinearMap.range f` for strict `f`. -/
noncomputable def cokerFLModule {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (f : M
  →ₗ[R] N) (hf : IsFilteredPhiHom DM DN f) (hstr : IsStrictFilteredHom DM DN f) :
    FilteredPhiModule R n (N ⧸ LinearMap.range f) where
  fil s := Submodule.map (LinearMap.range f).mkQ (DN.fil s)
  phiStep s :=
    let qi := LinearMap.codRestrict (Submodule.map (LinearMap.range f).mkQ (DN.fil s))
      ((LinearMap.range f).mkQ.comp (DN.fil s).subtype) (fun y ↦ ⟨y.1, y.2, rfl⟩)
    (Submodule.liftQ (LinearMap.ker qi) ((LinearMap.range f).mkQ.comp (DN.phiStep s)) (coker_ker_le
      f hf hstr s)).comp (qi.quotKerEquivOfSurjective (fun ⟨_, ⟨y, hy, rfl⟩⟩ ↦ ⟨⟨y, hy⟩,
      rfl⟩)).symm.toLinearMap
theorem isFilteredPhiHom_coker_mkQ {DM : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (f
  : M →ₗ[R] N) (hf : IsFilteredPhiHom DM DN f) (hstr : IsStrictFilteredHom DM DN f) :
  IsFilteredPhiHom DN (cokerFLModule f hf hstr) (LinearMap.range f).mkQ := by
  refine ⟨fun _ y ↦ ⟨y.1, y.2, rfl⟩, fun s y _ ↦ ?_⟩
  let qi := LinearMap.codRestrict (Submodule.map (LinearMap.range f).mkQ (DN.fil s))
    ((LinearMap.range f).mkQ.comp (DN.fil s).subtype) (fun z ↦ ⟨z.1, z.2, rfl⟩)
  have hsurj : Function.Surjective qi := fun ⟨_, ⟨z, hz, rfl⟩⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
  have hsymm : (qi.quotKerEquivOfSurjective hsurj).symm (qi y) = Submodule.Quotient.mk y :=
    (qi.quotKerEquivOfSurjective hsurj).injective (by simp)
  exact (congrArg (Submodule.liftQ (LinearMap.ker qi) _ (coker_ker_le f hf hstr s)) hsymm).symm
theorem isAdmissibleFLModule_cokerFLModule {l : ℕ} {DM : FilteredPhiModule R n M} {DN :
  FilteredPhiModule R n N} (hN : IsAdmissibleFLModule l DN) (f : M →ₗ[R] N) (hf : IsFilteredPhiHom
  DM DN f) (hstr : IsStrictFilteredHom DM DN f) : IsAdmissibleFLModule l (cokerFLModule f hf hstr)
  := by
  let I := LinearMap.range f
  have hcomm := (isFilteredPhiHom_coker_mkQ f hf hstr).2
  refine ⟨fun j ↦ Submodule.map_mono (hN.1 j), (congrArg (Submodule.map I.mkQ) hN.2.1).trans
    ((Submodule.map_top I.mkQ).trans (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective I))), ?_,
    LinearMap.range_eq_top.mpr fun q ↦ ?_⟩
  · rintro j ⟨_, ⟨y, hy1, rfl⟩⟩ hx0
    rw [← hcomm j.castSucc ⟨y, hN.1 j hy1⟩ hx0, ← hcomm j.succ ⟨y, hy1⟩ ⟨y, hy1, rfl⟩, hN.2.2.1 j
      ⟨y, hy1⟩ (hN.1 j hy1), map_smul]
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I q
    obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp hN.2.2.2 y
    refine ⟨fun s ↦ ⟨I.mkQ (u s).1, ⟨(u s).1, (u s).2, rfl⟩⟩, ?_⟩
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ (hcomm s (u s) ⟨(u s).1, (u s).2, rfl⟩).symm
theorem isAdmissibleFLModule_kerFLModule [Finite N] {l k : ℕ} (hlk : (l : R) ^ k = 0) {DM
  : FilteredPhiModule R n M} {DN : FilteredPhiModule R n N} (hM : IsAdmissibleFLModule l DM) (hN :
  IsAdmissibleFLModule l DN) (f : M →ₗ[R] N) (hf : IsFilteredPhiHom DM DN f) : IsAdmissibleFLModule
  l (kerFLModule f hf) := by
  have hstr := isStrictFilteredHom_of_admissible hlk hM hN hf
  refine ⟨fun j _ hx ↦ hM.1 j hx, eq_top_iff.mpr fun x _ ↦ (show x.1 ∈ DM.fil 0 from hM.2.1.symm ▸
    Submodule.mem_top), fun j x hx0 ↦ Subtype.ext (hM.2.2.1 j ⟨x.1.1, x.2⟩ hx0),
    LinearMap.range_eq_top.mpr fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp hM.2.2.2 y.1
  let f0 := mapFil0 f hf.1
  have hf0_ker : f0 u ∈ LinearMap.ker (windowSumPhi DN) := LinearMap.mem_ker.mpr (by
    have hs : windowSumPhi DN (f0 u) = f (windowSumPhi DM u) := by
      simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ (hf.2 s (u s) (hf.1 s (u s))).symm
    exact hs.trans (hu ▸ y.2))
  rw [ker_windowSumPhi_eq_range_windowRelMap l DN hN] at hf0_ker
  rcases hf0_ker with ⟨z, hz⟩
  have hcoe : ∀ j : Fin n, (windowRelMap l DN hN.1 z j.castSucc).1 = (z j).1 - ((Fin.cases (motive
    := fun s ↦ (∀ t : Fin n, DN.fil t.succ) →ₗ[R] DN.fil s)
        0 (fun t ↦ (l : R) • LinearMap.proj t) j.castSucc z) : N) := by simp [windowRelMap]
  have hz_im : ∀ (m : ℕ) (hm : m < n), (z ⟨m, hm⟩).1 ∈ LinearMap.range f := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      have h0 := congrArg (fun w ↦ (w (⟨0, hm⟩ : Fin n).castSucc).1) hz
      rw [hcoe, show (⟨0, hm⟩ : Fin n).castSucc = 0 from rfl, Fin.cases_zero] at h0
      change (z ⟨0, hm⟩).1 - 0 = f (u 0).1 at h0
      exact (sub_zero (z ⟨0, hm⟩).1 ▸ h0 : (z ⟨0, hm⟩).1 = f (u 0).1) ▸ ⟨(u 0).1, rfl⟩
    | succ m ih =>
      intro hm1
      let jP : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
      have hk := congrArg (fun w ↦ (w (⟨m + 1, hm1⟩ : Fin n).castSucc).1) hz
      rw [hcoe, show (⟨m + 1, hm1⟩ : Fin n).castSucc = jP.succ from rfl, Fin.cases_succ] at hk
      change (z ⟨m + 1, hm1⟩).1 - (l : R) • (z jP).1 = f (u jP.succ).1 at hk
      exact (sub_eq_iff_eq_add.mp hk) ▸ Submodule.add_mem _ ⟨(u jP.succ).1, rfl⟩ (Submodule.smul_mem
        _ (l : R) (ih (Nat.lt_of_succ_lt hm1)))
  have hex : ∀ j : Fin n, ∃ x : DM.fil j.succ, f x.1 = (z j).1 := fun j ↦ by
    have hzj : (z j).1 ∈ DN.fil j.succ ⊓ LinearMap.range f := ⟨(z j).2, hz_im j.1 j.2⟩
    rw [← hstr j.succ] at hzj
    rcases hzj with ⟨x, hx, hfx⟩
    exact ⟨⟨x, hx⟩, hfx⟩
  choose z1 hz1 using hex
  let u' := u - windowRelMap l DM hM.1 z1
  have hf0u' : f0 u' = 0 := by
    rw [map_sub, mapFil0_windowRelMap l hM.1 hN.1 _ hf.1 z1, show mapFil1 f hf.1 z1 = z from funext
      fun j ↦ Subtype.ext (hz1 j), hz, sub_self]
  refine ⟨fun s ↦ ⟨⟨(u' s).1, congrArg (fun w : ∀ t, DN.fil t ↦ (w s).1) hf0u'⟩, (u' s).2⟩,
    Subtype.ext ?_⟩
  have hrel0 := LinearMap.mem_ker.mp (range_windowRelMap_le_ker_windowSumPhi hM.1 hM.2.2.1 ⟨z1,
    rfl⟩)
  have hsum : ∀ w : ∀ s, (kerFLModule f hf).fil s, (windowSumPhi (kerFLModule f hf) w).1 =
    windowSumPhi DM (fun s ↦ ⟨(w s).1.1, (w s).2⟩) := fun w ↦ by
      rw [windowSumPhi, windowSumPhi, LinearMap.sum_apply, LinearMap.sum_apply]
      exact map_sum (LinearMap.ker f).subtype _ _
  rw [hsum, show (fun s ↦ (⟨(u' s).1, (u' s).2⟩ : DM.fil s)) = u' from rfl, map_sub, hu, hrel0,
    sub_zero]
/-- Direct product of two filtered `φ`-modules `D₁` and `D₂` on `M₁ × M₂`. -/
def prodFLModule (D₁ : FilteredPhiModule R n M₁) (D₂ : FilteredPhiModule R n M₂) :
    FilteredPhiModule R n (M₁ × M₂) where
  fil s := ⟨⟨⟨{p : M₁ × M₂ | p.1 ∈ D₁.fil s ∧ p.2 ∈ D₂.fil s}, fun ha hb ↦ ⟨(D₁.fil s).add_mem ha.1
    hb.1, (D₂.fil s).add_mem ha.2 hb.2⟩⟩, ⟨(D₁.fil s).zero_mem, (D₂.fil s).zero_mem⟩⟩, fun r _ hx ↦
    ⟨(D₁.fil s).smul_mem r hx.1, (D₂.fil s).smul_mem r hx.2⟩⟩
  phiStep s := ⟨⟨fun x ↦ (D₁.phiStep s ⟨x.1.1, x.2.1⟩, D₂.phiStep s ⟨x.1.2, x.2.2⟩), fun x y ↦
    Prod.ext (map_add (D₁.phiStep s) ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩) (map_add (D₂.phiStep s) ⟨x.1.2,
    x.2.2⟩ ⟨y.1.2, y.2.2⟩)⟩, fun r x ↦ Prod.ext (map_smul (D₁.phiStep s) r ⟨x.1.1, x.2.1⟩) (map_smul
    (D₂.phiStep s) r ⟨x.1.2, x.2.2⟩)⟩
theorem isAdmissibleFLModule_prodFLModule {l : ℕ} {D₁ : FilteredPhiModule R n M₁} {D₂ :
  FilteredPhiModule R n M₂} (h₁ : IsAdmissibleFLModule l D₁) (h₂ : IsAdmissibleFLModule l D₂) :
  IsAdmissibleFLModule l (prodFLModule D₁ D₂) := by
  refine ⟨fun j _ hx ↦ ⟨h₁.1 j hx.1, h₂.1 j hx.2⟩, eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ⟨(show x₁ ∈
    D₁.fil 0 from h₁.2.1.symm ▸ Submodule.mem_top), (show x₂ ∈ D₂.fil 0 from h₂.2.1.symm ▸
    Submodule.mem_top)⟩, fun j x hx0 ↦ Prod.ext (h₁.2.2.1 j ⟨x.1.1, x.2.1⟩ hx0.1) (h₂.2.2.1 j
    ⟨x.1.2, x.2.2⟩ hx0.2), LinearMap.range_eq_top.mpr fun ⟨y₁, y₂⟩ ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := LinearMap.range_eq_top.mp h₁.2.2.2 y₁
  obtain ⟨u₂, rfl⟩ := LinearMap.range_eq_top.mp h₂.2.2.2 y₂
  refine ⟨fun s ↦ ⟨((u₁ s).1, (u₂ s).1), ⟨(u₁ s).2, (u₂ s).2⟩⟩, ?_⟩
  let fstHom : (M₁ × M₂) →+ M₁ := ⟨⟨Prod.fst, rfl⟩, fun _ _ ↦ rfl⟩
  let sndHom : (M₁ × M₂) →+ M₂ := ⟨⟨Prod.snd, rfl⟩, fun _ _ ↦ rfl⟩
  simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact Prod.ext (map_sum fstHom _ _) (map_sum sndHom _ _)
/-- Short exactness `0 → M' → M → M'' → 0` of linear maps `f` and `g`. -/
def IsShortExactFL (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') : Prop := Function.Injective f ∧
  LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g
theorem isShortExactFL_ker_of_surjective {g : M →ₗ[R] N} (hg : Function.Surjective g) :
  IsShortExactFL (LinearMap.ker g).subtype g := ⟨Submodule.injective_subtype _,
  Submodule.range_subtype _, hg⟩
theorem natCard_fil_eq_mul_of_isShortExactFL [Finite M] [Finite M''] {l k : ℕ} (hlk : (l
  : R) ^ k = 0) {DM' : FilteredPhiModule R n M'} {DM : FilteredPhiModule R n M} {DM'' :
  FilteredPhiModule R n M''} (hM' : IsAdmissibleFLModule l DM') (hM : IsAdmissibleFLModule l DM)
  (hM'' : IsAdmissibleFLModule l DM'') {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} (hf : IsFilteredPhiHom DM'
  DM f) (hg : IsFilteredPhiHom DM DM'' g) (hses : IsShortExactFL f g) (s : Fin (n + 1)) : Nat.card
  (DM.fil s) = Nat.card (DM'.fil s) * Nat.card (DM''.fil s) := by
  have hstr_f := isStrictFilteredHom_of_admissible hlk hM' hM hf
  have hstr_g := isStrictFilteredHom_of_admissible hlk hM hM'' hg
  let fFil := LinearMap.codRestrict (DM.fil s) (f.comp (DM'.fil s).subtype) (hf.1 s)
  let gFil := LinearMap.codRestrict (DM''.fil s) (g.comp (DM.fil s).subtype) (hg.1 s)
  have hg_surj : Function.Surjective gFil := fun z ↦ by
    have hz : z.1 ∈ DM''.fil s ⊓ LinearMap.range g := ⟨z.2, hses.2.2 z.1⟩
    rw [← hstr_g s] at hz
    rcases hz with ⟨y, hyM, hgy⟩
    exact ⟨⟨y, hyM⟩, Subtype.ext hgy⟩
  have hker_eq : LinearMap.ker gFil = LinearMap.range fFil := by
    ext y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy_inf : y.1 ∈ DM.fil s ⊓ LinearMap.range f := ⟨y.2, hses.2.1.symm ▸ congrArg Subtype.val
        hy⟩
      rw [← hstr_f s] at hy_inf
      rcases hy_inf with ⟨x, hx, hfx⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp ((SetLike.ext_iff.mp hses.2.1 (f x.1)).mp ⟨x.1, rfl⟩))
  have hlag := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker gFil)
  rwa [Nat.card_congr (gFil.quotKerEquivOfSurjective hg_surj).toEquiv, hker_eq, (Nat.card_congr
    (LinearEquiv.ofInjective fFil fun _ _ hx ↦ Subtype.ext (hses.1 (congrArg Subtype.val
    hx))).toEquiv).symm] at hlag
/-- Dual filtration on `Module.Dual R M`: `⊤` at `0` and `(D.fil j.rev.succ)^⊥` at `j.succ`. -/
def dualFiltration (D : FilteredPhiModule R n M) (r : Fin (n + 1)) : Submodule R (Module.Dual R M)
  := Fin.cases ⊤ (fun j : Fin n ↦ (D.fil (Fin.rev j).succ).dualAnnihilator) r
@[scoped simp] theorem dualFiltration_zero (D : FilteredPhiModule R n M) : dualFiltration D 0 = ⊤ :=
  Fin.cases_zero
@[scoped simp] theorem dualFiltration_succ (D : FilteredPhiModule R n M) (j : Fin n) :
  dualFiltration D j.succ = (D.fil (Fin.rev j).succ).dualAnnihilator := Fin.cases_succ j
end
/-! ### 4. Internal Contravariant Cartier Duality over `ZMod (l ^ k)` -/
private theorem exists_nat_quot_rem {d : ℕ} (hd : 0 < d) (m : ℕ) : ∃ q r : ℕ, m = d * q + r ∧ r < d
  := by
  induction m with
  | zero => exact ⟨0, 0, (Nat.mul_zero d).symm, hd⟩
  | succ m ih =>
    obtain ⟨q, r, hnr, hr⟩ := ih
    exact if hr1 : r + 1 < d then ⟨q, r + 1, by omega, hr1⟩ else
      ⟨q + 1, 0, by rw [hnr, Nat.add_assoc, (by omega : r + 1 = d), ← Nat.mul_succ, Nat.add_zero],
        hd⟩
private theorem exists_principal_gen_zmod (m : ℕ) [NeZero m] (I : Ideal (ZMod m)) : ∃ d q : ℕ, m = d
  * q ∧ (∀ x : ZMod m, x ∈ I ↔ ∃ t : ℕ, x = ((d * t : ℕ) : ZMod m)) := by
  classical
  by_cases hEx : ∃ d : ℕ, 0 < d ∧ d < m ∧ (d : ZMod m) ∈ I
  · have hd_spec := Nat.find_spec hEx
    have hd_div : ∀ r0 : ℕ, (r0 : ZMod m) ∈ I → ∃ t : ℕ, r0 = Nat.find hEx * t := fun r0 hn ↦ by
      obtain ⟨t, r, hnr, hr_lt⟩ := exists_nat_quot_rem hd_spec.1 r0
      by_cases hr0 : r = 0
      · exact ⟨t, by omega⟩
      · have heq : (r : ZMod m) = (r0 : ZMod m) - (t : ZMod m) * (Nat.find hEx : ZMod m) :=
          eq_sub_of_add_eq' (by simpa [mul_comm] using congrArg (Nat.cast (R := ZMod m)) hnr.symm)
        exact absurd ⟨Nat.pos_of_ne_zero hr0, lt_trans hr_lt hd_spec.2.1, heq ▸ I.sub_mem hn
          (I.mul_mem_left _ hd_spec.2.2)⟩ (Nat.find_min hEx hr_lt)
    obtain ⟨q, hmq⟩ := hd_div m (by simp)
    refine ⟨Nat.find hEx, q, hmq, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    · obtain ⟨t, ht⟩ := hd_div x.val (by simpa [ZMod.natCast_zmod_val] using hx)
      exact ⟨t, by rw [← ZMod.natCast_zmod_val x, ht]⟩
    · simpa [ht, mul_comm] using I.mul_mem_left (t : ZMod m) hd_spec.2.2
  · refine ⟨m, 1, (Nat.mul_one m).symm, fun x ↦ ⟨fun hx ↦ ⟨0, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    · by_cases hv : x.val = 0
      · rw [← ZMod.natCast_zmod_val x, hv, Nat.mul_zero, Nat.cast_zero]
      · exact absurd ⟨x.val, Nat.pos_of_ne_zero hv, ZMod.val_lt x,
          by simpa [ZMod.natCast_zmod_val] using hx⟩ hEx
    · simp [ht]
private theorem zmod_eq_mul_of_mul_eq_zero {m a b : ℕ} [NeZero m] (hm : m = a * b) {y : ZMod m} (hy
  : (b : ZMod m) * y = 0) : ∃ c : ℕ, y = ((a * c : ℕ) : ZMod m) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by simpa [h0] using hm)
  have h0 : ((b * y.val : ℕ) : ZMod m) = 0 := by rwa [Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (b * y.val) m).mp h0
  have hy_ac : y.val = a * c := Nat.mul_left_cancel hb (by
    rw [hc, hm]
    ring)
  exact ⟨c, by rw [← ZMod.natCast_zmod_val y, hy_ac]⟩
theorem zmod_baer (m : ℕ) [NeZero m] : Module.Baer (ZMod m) (ZMod m) := fun I g ↦ by
  obtain ⟨d, q, hmq, hI⟩ := exists_principal_gen_zmod m I
  have hd_mem : (d : ZMod m) ∈ I := (hI (d : ZMod m)).mpr ⟨1, by simp⟩
  have hgy : (q : ZMod m) * g ⟨(d : ZMod m), hd_mem⟩ = 0 := by
    rw [← smul_eq_mul, ← map_smul, show (q : ZMod m) • (⟨(d : ZMod m), hd_mem⟩ : I) = 0 from
      Subtype.ext (by simp [← Nat.cast_mul, mul_comm, ← hmq]), map_zero]
  obtain ⟨c, hc⟩ := zmod_eq_mul_of_mul_eq_zero hmq hgy
  refine ⟨⟨⟨fun x ↦ x * (c : ZMod m), fun a b ↦ add_mul a b _⟩, fun r a ↦ mul_assoc r a _⟩, fun x hx
    ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (hI x).mp hx
  have hsub : (⟨((d * t : ℕ) : ZMod m), hx⟩ : I) = (t : ZMod m) • ⟨(d : ZMod m), hd_mem⟩ :=
    Subtype.ext (by simp [mul_comm])
  rw [hsub, map_smul, hc]
  simp [mul_assoc, mul_left_comm, mul_comm]
theorem surjective_dualMap_zmod_of_injective {m : ℕ} [NeZero m] {M' M : Type*} [AddCommGroup M']
  [Module (ZMod m) M'] [AddCommGroup M] [Module (ZMod m) M] {f : M' →ₗ[ZMod m] M} (hf :
  Function.Injective f) : Function.Surjective (LinearMap.dualMap f) := by
  have hinj := Module.Baer.injective (zmod_baer m)
  exact fun φ ↦ @Module.Injective.extension_property (ZMod m) _ _ (ZMod m) _ _ hinj M' _ _ M _ _ f
    hf φ
private theorem dualMap_shortExact_zmod (m : ℕ) [NeZero m] {M' M M'' : Type*} [AddCommGroup M']
  [Module (ZMod m) M'] [AddCommGroup M] [Module (ZMod m) M] [AddCommGroup M''] [Module (ZMod m) M'']
  {f : M' →ₗ[ZMod m] M} {g : M →ₗ[ZMod m] M''} (hses : IsShortExactFL f g) : IsShortExactFL
  (LinearMap.dualMap g) (LinearMap.dualMap f) := by
  refine ⟨fun φ₁ φ₂ hφ ↦ LinearMap.ext fun z ↦ (hses.2.2 z).choose_spec ▸ DFunLike.congr_fun hφ
    (hses.2.2 z).choose, le_antisymm ?_ ?_, surjective_dualMap_zmod_of_injective hses.1⟩
  · rintro _ ⟨φ, rfl⟩
    exact LinearMap.ext fun x ↦ (congrArg φ (LinearMap.mem_ker.mp (hses.2.1 ▸ ⟨x, rfl⟩))).trans
      (map_zero φ)
  · intro ψ hψ
    have hker_le : LinearMap.ker g ≤ LinearMap.ker ψ := fun _ hy ↦ by
      rcases hses.2.1.symm ▸ hy with ⟨x, rfl⟩
      exact DFunLike.congr_fun hψ x
    let eqv := g.quotKerEquivOfSurjective hses.2.2
    exact ⟨(Submodule.liftQ (LinearMap.ker g) ψ hker_le).comp eqv.symm.toLinearMap, LinearMap.ext
      fun x ↦ congrArg (Submodule.liftQ (LinearMap.ker g) ψ hker_le) (eqv.injective (by simp [eqv])
      : eqv.symm (g x) = Submodule.Quotient.mk x)⟩
private theorem finite_dual_zmod (m : ℕ) [NeZero m] {W : Type*} [AddCommGroup W] [Module (ZMod m) W]
  [Finite W] : Finite (Module.Dual (ZMod m) W) := Finite.of_injective (fun φ : Module.Dual (ZMod m)
  W ↦ (φ : W → ZMod m)) DFunLike.coe_injective
private theorem zmod_quot_ideal_embed (m : ℕ) [NeZero m] (I : Ideal (ZMod m)) : ∃ ψ : ZMod m ⧸ I
  →ₗ[ZMod m] ZMod m, Function.Injective ψ ∧ ∀ φ : Module.Dual (ZMod m) (ZMod m ⧸ I), φ
  (Submodule.Quotient.mk 1) ∈ LinearMap.range ψ := by
  obtain ⟨d, q, hmq, hI⟩ := exists_principal_gen_zmod m I
  let ψ : ZMod m ⧸ I →ₗ[ZMod m] ZMod m := Submodule.liftQ I ⟨⟨fun r ↦ r * (q : ZMod m), fun a b ↦
    add_mul a b _⟩, fun r a ↦ mul_assoc r a _⟩ (fun r hr ↦ by
      obtain ⟨t, rfl⟩ := (hI r).mp hr
      change ((d * t : ℕ) : ZMod m) * (q : ZMod m) = 0
      rw [Nat.cast_mul, mul_right_comm, ← Nat.cast_mul, ← hmq, ZMod.natCast_self, zero_mul])
  refine ⟨ψ, (injective_iff_map_eq_zero ψ).mpr fun z hz ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I z
    have hqr : (q : ZMod m) * r = 0 := mul_comm r (q : ZMod m) ▸ (hz : r * (q : ZMod m) = 0)
    exact (Submodule.Quotient.mk_eq_zero I).mpr ((hI r).mpr (zmod_eq_mul_of_mul_eq_zero hmq hqr))
  · have hφd : (d : ZMod m) * φ (Submodule.Quotient.mk 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, show (d : ZMod m) • (Submodule.Quotient.mk 1 : ZMod m ⧸ I) = 0
        from (Submodule.Quotient.mk_eq_zero I).mpr ((hI _).mpr ⟨1, by simp⟩), map_zero]
    obtain ⟨t, ht⟩ := zmod_eq_mul_of_mul_eq_zero (hmq.trans (Nat.mul_comm d q)) hφd
    refine ⟨Submodule.Quotient.mk (t : ZMod m), ?_⟩
    change (t : ZMod m) * (q : ZMod m) = φ (Submodule.Quotient.mk 1)
    rw [ht, Nat.cast_mul, mul_comm]
theorem injective_dualEval_zmod (m : ℕ) [NeZero m] (M : Type*) [AddCommGroup M] [Module (ZMod m) M]
  : Function.Injective (Module.Dual.eval (ZMod m) M) := (injective_iff_map_eq_zero _).mpr fun x hx ↦
  by
    let sp : ZMod m →ₗ[ZMod m] M := LinearMap.toSpanSingleton (ZMod m) M x
    obtain ⟨ψ, hψ_inj, _⟩ := zmod_quot_ideal_embed m (LinearMap.ker sp)
    obtain ⟨φ, hφ⟩ := surjective_dualMap_zmod_of_injective (LinearMap.range sp).injective_subtype
      (ψ.comp sp.quotKerEquivRange.symm.toLinearMap)
    have hsymm1 : sp.quotKerEquivRange.symm ⟨x, ⟨1, one_smul _ x⟩⟩ = Submodule.Quotient.mk 1 :=
      sp.quotKerEquivRange.injective (by
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (one_smul (ZMod m) x).symm)
    have hψ1 : ψ (Submodule.Quotient.mk 1) = 0 := by
      have hev : (ψ.comp sp.quotKerEquivRange.symm.toLinearMap) ⟨x, ⟨1, one_smul _ x⟩⟩ = φ x :=
        DFunLike.congr_fun hφ.symm ⟨x, ⟨1, one_smul _ x⟩⟩
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm1] at hev
      exact hev.trans (DFunLike.congr_fun hx φ)
    simpa [sp] using LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp (hψ_inj (hψ1.trans
      (map_zero ψ).symm)))
private theorem natCard_dual_zmod_le.{u} (m : ℕ) [NeZero m] (M : Type u) [AddCommGroup M] [Module
  (ZMod m) M] [Finite M] : Nat.card (Module.Dual (ZMod m) M) ≤ Nat.card M := by
  suffices hs : ∀ c : ℕ, ∀ (W : Type u) [AddCommGroup W] [Module (ZMod m) W] [Finite W], Nat.card W
    = c → Nat.card (Module.Dual (ZMod m) W) ≤ c from hs (Nat.card M) M rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro W _ _ _ hc
    have _hd_fin := finite_dual_zmod m (W := W)
    by_cases hsub : Subsingleton W
    · exact le_of_eq (hc ▸ Nat.card_unique.trans Nat.card_unique.symm)
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
      let sp : ZMod m →ₗ[ZMod m] W := LinearMap.toSpanSingleton (ZMod m) W x₀
      let C : Submodule (ZMod m) W := LinearMap.range sp
      let I : Ideal (ZMod m) := LinearMap.ker sp
      have _hnt : Nontrivial C := ⟨⟨0, C.zero_mem⟩, ⟨x₀, ⟨1, one_smul _ x₀⟩⟩, fun h ↦ hx₀ (congrArg
        Subtype.val h).symm⟩
      have hW_split := Submodule.card_eq_card_quotient_mul_card C
      have _hq_fin := Finite.of_surjective _ (Submodule.mkQ_surjective C)
      have hquot_lt : Nat.card (W ⧸ C) < c := by
        rw [← hc, hW_split, mul_comm]
        exact lt_mul_of_one_lt_right (Nat.card_pos (α := W ⧸ C)) Finite.one_lt_card
      obtain ⟨ψ, hψ_inj, hψ_mem⟩ := zmod_quot_ideal_embed m I
      have hinjQ : Function.Injective (fun φ : Module.Dual (ZMod m) (ZMod m ⧸ I) ↦ (⟨φ
        (Submodule.Quotient.mk 1), hψ_mem φ⟩ : LinearMap.range ψ)) := fun φ₁ φ₂ h12 ↦ LinearMap.ext
        fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I q
          have h1 : φ₁ (Submodule.Quotient.mk 1) = φ₂ (Submodule.Quotient.mk 1) := congrArg
            Subtype.val h12
          rw [show (Submodule.Quotient.mk r : ZMod m ⧸ I) = r • Submodule.Quotient.mk 1 by
            change Submodule.Quotient.mk r = Submodule.Quotient.mk (r * 1)
            rw [mul_one], map_smul, map_smul, h1]
      let eqvC := sp.quotKerEquivRange
      have hdualC_le : Nat.card (Module.Dual (ZMod m) C) ≤ Nat.card C := by
        let eqvDC : Module.Dual (ZMod m) C ≃ Module.Dual (ZMod m) (ZMod m ⧸ I) := ⟨fun φ ↦ φ.comp
          eqvC.toLinearMap, fun η ↦ η.comp eqvC.symm.toLinearMap,
            fun φ ↦ LinearMap.ext fun _ ↦ by simp, fun η ↦ LinearMap.ext fun _ ↦ by simp⟩
        rw [Nat.card_congr eqvDC, ← Nat.card_congr eqvC.toEquiv, Nat.card_congr
          (LinearEquiv.ofInjective ψ hψ_inj).toEquiv]
        exact Nat.card_le_card_of_injective _ hinjQ
      have hd_ses := dualMap_shortExact_zmod m ⟨C.injective_subtype, (Submodule.range_subtype
        C).trans C.ker_mkQ.symm, Submodule.mkQ_surjective C⟩
      have hd_split := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (LinearMap.dualMap
        C.subtype))
      rw [Nat.card_congr ((LinearMap.dualMap C.subtype).quotKerEquivOfSurjective
        hd_ses.2.2).toEquiv, ← hd_ses.2.1, (Nat.card_congr (LinearEquiv.ofInjective _
        hd_ses.1).toEquiv).symm] at hd_split
      rw [hd_split, ← hc, hW_split, mul_comm (Nat.card C)]
      exact Nat.mul_le_mul (ih _ hquot_lt (W ⧸ C) rfl) hdualC_le
theorem natCard_dual_zmod_eq.{u} (m : ℕ) [NeZero m] (M : Type u) [AddCommGroup M] [Module (ZMod m)
  M] [Finite M] : Nat.card (Module.Dual (ZMod m) M) = Nat.card M := by
  have _hf1 := finite_dual_zmod m (W := M)
  have _hf2 := finite_dual_zmod m (W := Module.Dual (ZMod m) M)
  exact le_antisymm (natCard_dual_zmod_le m M) (le_trans (Nat.card_le_card_of_injective _
    (injective_dualEval_zmod m M)) (natCard_dual_zmod_le m (Module.Dual (ZMod m) M)))
theorem bijective_dualEval_zmod (m : ℕ) [NeZero m] (M : Type*) [AddCommGroup M] [Module (ZMod m) M]
  [Finite M] : Function.Bijective (Module.Dual.eval (ZMod m) M) := by
  have _hf1 := finite_dual_zmod m (W := M)
  have _hf2 := finite_dual_zmod m (W := Module.Dual (ZMod m) M)
  exact bijective_of_injective_of_natCard_eq (injective_dualEval_zmod m M) ((natCard_dual_zmod_eq m
    _).trans (natCard_dual_zmod_eq m M)).symm
/-- **Double-Dual Reflexivity Isomorphism (`tCrisEvalEquiv`)** for finite `ZMod (l ^ k)`-modules. -/
noncomputable def tCrisEvalEquiv (l k : ℕ) [NeZero (l ^ k)] (M : Type*) [AddCommGroup M] [Module
  (ZMod (l ^ k)) M] [Finite M] : M ≃ₗ[ZMod (l ^ k)] Module.Dual (ZMod (l ^ k)) (Module.Dual (ZMod (l
  ^ k)) M) := LinearEquiv.ofBijective (Module.Dual.eval (ZMod (l ^ k)) M) (bijective_dualEval_zmod
  (l ^ k) M)
@[scoped simp] theorem tCrisEvalEquiv_apply (l k : ℕ) [NeZero (l ^ k)] (M : Type*) [AddCommGroup M]
  [Module (ZMod (l ^ k)) M] [Finite M] (x : M) (φ : Module.Dual (ZMod (l ^ k)) M) : tCrisEvalEquiv l
  k M x φ = φ x := rfl
theorem dualCoannihilator_dualAnnihilator_zmod (m : ℕ) [NeZero m] {M : Type*} [AddCommGroup M]
  [Module (ZMod m) M] (W : Submodule (ZMod m) M) : W.dualAnnihilator.dualCoannihilator = W :=
  le_antisymm (fun x hx ↦ (Submodule.Quotient.mk_eq_zero W).mp (injective_dualEval_zmod m (M ⧸ W)
  (LinearMap.ext fun ψ ↦ ((Submodule.mem_dualCoannihilator _).mp hx (ψ.comp W.mkQ)
  ((Submodule.mem_dualAnnihilator _).mpr fun w hw ↦ by
            simp [(Submodule.Quotient.mk_eq_zero W).mpr hw])).trans (map_zero ψ).symm)))
    (fun x hx ↦ (Submodule.mem_dualCoannihilator _).mpr fun φ hφ ↦ (Submodule.mem_dualAnnihilator
      _).mp hφ x hx)
theorem natCard_dual_unramified_rank3 (l k f : ℕ) [NeZero (l ^ k)] : Nat.card (Module.Dual (ZMod (l
  ^ k)) (Fin f → Fin 3 → ZMod (l ^ k))) = (l ^ k) ^ (3 * f) := by
  rw [natCard_dual_zmod_eq (l ^ k), Nat.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_pi, Nat.card_zmod]
  rw [← pow_mul, mul_comm 3 f]
/-- Contravariant Cartier dual action `LinearMap.dualMap` on `ZMod (l ^ k)`-linear maps. -/
def tCrisDualMap (l k : ℕ) {M N : Type*} [AddCommGroup M] [Module (ZMod (l ^ k)) M] [AddCommGroup N]
  [Module (ZMod (l ^ k)) N] (f : M →ₗ[ZMod (l ^ k)] N) : Module.Dual (ZMod (l ^ k)) N →ₗ[ZMod (l ^
  k)] Module.Dual (ZMod (l ^ k)) M := LinearMap.dualMap f
theorem tCrisDualMap_shortExact (l k : ℕ) [NeZero (l ^ k)] {M' M M'' : Type*} [AddCommGroup M']
  [Module (ZMod (l ^ k)) M'] [AddCommGroup M] [Module (ZMod (l ^ k)) M] [AddCommGroup M''] [Module
  (ZMod (l ^ k)) M''] {f : M' →ₗ[ZMod (l ^ k)] M} {g : M →ₗ[ZMod (l ^ k)] M''} (hses :
  IsShortExactFL f g) : IsShortExactFL (tCrisDualMap l k g) (tCrisDualMap l k f) :=
  dualMap_shortExact_zmod (l ^ k) hses
section
variable (l k n : ℕ) {M N : Type*} [AddCommGroup M] [Module (ZMod (l ^ k)) M] [AddCommGroup N]
  [Module (ZMod (l ^ k)) N]
private theorem dualPair_step_eq {D : FilteredPhiModule (ZMod (l ^ k)) n M} (hdec : IsDecreasingFil
  D) (r s : Fin (n + 1)) (φ : Module.Dual (ZMod (l ^ k)) M) (hφ : φ ∈ dualFiltration D r) (x : D.fil
  s) : nonnegIntPow (l : ZMod (l ^ k)) ((n : ℤ) - (r.1 : ℤ) - (s.1 : ℤ) + 1) * φ x.1 = (l : ZMod (l
  ^ k)) * (nonnegIntPow (l : ZMod (l ^ k)) ((n : ℤ) - (r.1 : ℤ) - (s.1 : ℤ)) * φ x.1) := by
  by_cases hle0 : 0 ≤ (n : ℤ) - (r.1 : ℤ) - (s.1 : ℤ)
  · rw [nonnegIntPow_add_one_of_nonneg _ hle0, mul_assoc]
  · cases r using Fin.cases with
    | zero =>
      have hs2 := s.2
      rw [Fin.val_zero] at hle0
      omega
    | succ j =>
      rw [dualFiltration_succ, Submodule.mem_dualAnnihilator] at hφ
      have hrev := Fin.val_rev j
      have hj := j.2
      rw [hφ x.1 (fil_antitone hdec (show (Fin.rev j).succ ≤ s by
        change (Fin.rev j).1 + 1 ≤ s.1
        rw [Fin.val_succ] at hle0
        omega) x.2), mul_zero, mul_zero, mul_zero]
/-- Auxiliary dual divided Frobenius pairing map on `∀ s : Fin (n + 1), D.fil s`. -/
def dualPairLin (D : FilteredPhiModule (ZMod (l ^ k)) n M) (r : Fin (n + 1)) : Module.Dual (ZMod (l
  ^ k)) M →ₗ[ZMod (l ^ k)] Module.Dual (ZMod (l ^ k)) (∀ s : Fin (n + 1), D.fil s) := ∑ s : Fin (n +
  1), nonnegIntPow (l : ZMod (l ^ k)) ((n : ℤ) - (r.1 : ℤ) - (s.1 : ℤ)) • LinearMap.dualMap ((D.fil
  s).subtype.comp (LinearMap.proj s))
theorem pairLin_le_ker (D : FilteredPhiModule (ZMod (l ^ k)) n M) (hdec : IsDecreasingFil D) (r :
  Fin (n + 1)) (lam : dualFiltration D r) : LinearMap.range (windowRelMap l D hdec) ≤ LinearMap.ker
  (dualPairLin l k n D r lam.1) := by
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker]
  simp only [dualPairLin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.dualMap_apply, LinearMap.proj_apply, smul_eq_mul, windowRelMap, LinearMap.pi_apply,
    LinearMap.sub_apply, Submodule.coe_subtype, map_sub, mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.sum_univ_succ, Fin.cases_zero]
  simp only [LinearMap.zero_apply, Submodule.coe_zero, map_zero, mul_zero, add_zero, zero_add,
    Fin.lastCases_castSucc, Fin.cases_succ, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.coe_inclusion, LinearMap.smul_apply, SetLike.val_smul, sub_eq_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show (n : ℤ) - (r.1 : ℤ) - (t.castSucc.1 : ℤ) = (n : ℤ) - (r.1 : ℤ) - (t.succ.1 : ℤ) + 1 by
    rw [Fin.val_castSucc, Fin.val_succ]
    omega, dualPair_step_eq l k n hdec r t.succ lam.1 lam.2 (z t), map_smul, smul_eq_mul]
  ring
/-- Internal contravariant Cartier dual filtered `φ`-module on `Module.Dual (ZMod (l ^ k)) M`. -/
noncomputable def tCrisDual [Finite M] (D : FilteredPhiModule (ZMod (l ^ k)) n M) (hD :
  IsAdmissibleFLModule l D) : FilteredPhiModule (ZMod (l ^ k)) n (Module.Dual (ZMod (l ^ k)) M)
    where
  fil := dualFiltration D
  phiStep r :=
    let liftMap : dualFiltration D r →ₗ[ZMod (l ^ k)] Module.Dual (ZMod (l ^ k)) ((∀ s : Fin (n +
      1), D.fil s) ⧸ LinearMap.range (windowRelMap l D hD.1)) :=
      { toFun := fun lam ↦ Submodule.liftQ (LinearMap.range (windowRelMap l D hD.1)) (dualPairLin l
        k n D r lam.1) (pairLin_le_ker l k n D hD.1 r lam)
        map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          simp only [Submodule.coe_add, map_add, Submodule.liftQ_apply, LinearMap.add_apply]
        map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          simp only [SetLike.val_smul, map_smul, Submodule.liftQ_apply, LinearMap.smul_apply,
            RingHom.id_apply] }
    (LinearMap.dualMap (tildePhiEquiv l D hD).symm.toLinearMap).comp liftMap
@[scoped simp] theorem tCrisDual_fil [Finite M] (D : FilteredPhiModule (ZMod (l ^ k)) n M) (hD :
  IsAdmissibleFLModule l D) (r : Fin (n + 1)) : (tCrisDual l k n D hD).fil r = dualFiltration D r :=
  rfl
theorem tCrisDual_phiStep_apply [Finite M] (D : FilteredPhiModule (ZMod (l ^ k)) n M) (hD :
  IsAdmissibleFLModule l D) (r s : Fin (n + 1)) (lam : (tCrisDual l k n D hD).fil r) (x : D.fil s) :
  (tCrisDual l k n D hD).phiStep r lam (D.phiStep s x) = nonnegIntPow (l : ZMod (l ^ k)) ((n : ℤ) -
  (r.1 : ℤ) - (s.1 : ℤ)) * lam.1 x.1 := by
  let uSing := Pi.single (M := fun t ↦ ↥(D.fil t)) s x
  have hsymm : (tildePhiEquiv l D hD).symm (D.phiStep s x) = Submodule.Quotient.mk uSing :=
    (tildePhiEquiv l D hD).injective (by simp [uSing])
  let lam0 : dualFiltration D r := ⟨lam.1, lam.2⟩
  change Submodule.liftQ (LinearMap.range (windowRelMap l D hD.1)) (dualPairLin l k n D r lam.1)
    (pairLin_le_ker l k n D hD.1 r lam0) ((tildePhiEquiv l D hD).symm (D.phiStep s x)) = _
  rw [hsymm, Submodule.liftQ_apply, dualPairLin, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_eq_single s]
  · simp [uSing]
  · exact fun t _ hts ↦ by simp [uSing, Pi.single_eq_of_ne hts]
  · exact fun hs ↦ absurd (Finset.mem_univ s) hs
theorem isAdmissibleFLModule_tCrisDual [NeZero (l ^ k)] [Finite M] (D : FilteredPhiModule (ZMod (l ^
  k)) n M) (hD : IsAdmissibleFLModule l D) : IsAdmissibleFLModule l (tCrisDual l k n D hD) := by
  let Dstar := tCrisDual l k n D hD
  have hexh : IsExhaustiveFil Dstar := by rw [IsExhaustiveFil, tCrisDual_fil, dualFiltration_zero]
  have hdec : IsDecreasingFil Dstar := fun ⟨m, hm⟩ φ hφ ↦ by
    cases m with
    | zero => exact hexh.symm ▸ Submodule.mem_top
    | succ p =>
      let j1 : Fin n := ⟨p + 1, hm⟩
      let j0 : Fin n := ⟨p, Nat.lt_of_succ_lt hm⟩
      have hj1 : j1.1 = p + 1 := rfl
      have hj0 : j0.1 = p := rfl
      change φ ∈ (tCrisDual l k n D hD).fil j1.succ at hφ
      change φ ∈ (tCrisDual l k n D hD).fil j0.succ
      rw [tCrisDual_fil, dualFiltration_succ, Submodule.mem_dualAnnihilator] at hφ ⊢
      have hr1 := Fin.val_rev j1
      have hr0 := Fin.val_rev j0
      exact fun x hx ↦ hφ x (fil_antitone hD.1 (show (Fin.rev j1).succ ≤ (Fin.rev j0).succ by
        change (Fin.rev j1).1 + 1 ≤ (Fin.rev j0).1 + 1
        omega) hx)
  have hcomp : IsDividedFrobCompatible l Dstar := fun j x hx0 ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp hD.2.2.2 y
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tCrisDual_phiStep_apply l k n D hD j.castSucc s ⟨x.1, hx0⟩ (u s), tCrisDual_phiStep_apply l
      k n D hD j.succ s x (u s), smul_eq_mul, show (n : ℤ) - (j.castSucc.1 : ℤ) - (s.1 : ℤ) = (n :
      ℤ) - (j.succ.1 : ℤ) - (s.1 : ℤ) + 1 by
        rw [Fin.val_castSucc, Fin.val_succ]
        omega, dualPair_step_eq l k n hD.1 j.succ s x.1 x.2 (u s)]
  refine ⟨hdec, hexh, hcomp, ?_⟩
  let W := LinearMap.range (windowSumPhi Dstar)
  suffices hzero : ∀ x : M, (∀ r (lam : Dstar.fil r), Dstar.phiStep r lam x = 0) → x = 0 by
    have hann_bot : W.dualAnnihilator = ⊥ := (Submodule.eq_bot_iff _).mpr fun Ψ hΨ ↦ by
      rw [Submodule.mem_dualAnnihilator] at hΨ
      let x := (tCrisEvalEquiv l k M).symm Ψ
      have hx_eq : tCrisEvalEquiv l k M x = Ψ := LinearEquiv.apply_symm_apply _ Ψ
      have hx0 : x = 0 := hzero x fun r lam ↦ by
        have h0 := hΨ (Dstar.phiStep r lam) ⟨Pi.single (M := fun t ↦ ↥(Dstar.fil t)) r lam,
          windowSumPhi_single Dstar r lam⟩
        rwa [← hx_eq, tCrisEvalEquiv_apply] at h0
      rw [← hx_eq, hx0, map_zero]
    change W = ⊤
    rw [← dualCoannihilator_dualAnnihilator_zmod (l ^ k) W, hann_bot, eq_top_iff]
    exact fun _ _ ↦ (Submodule.mem_dualCoannihilator _).mpr fun _ h0 ↦ h0 ▸ rfl
  intro x hx_ort
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp hD.2.2.2 x
  have hpush : ∀ (d : ℕ) (hd : d ≤ n), ∃ w : D.fil ⟨d, Nat.lt_succ_of_le hd⟩, x = D.phiStep ⟨d,
    Nat.lt_succ_of_le hd⟩ w + ∑ s : Fin (n + 1), if d < s.1 then D.phiStep s (u s) else 0 := fun d ↦
    by
    induction d with
    | zero =>
      refine fun _ ↦ ⟨u 0, ?_⟩
      change x = D.phiStep 0 (u 0) + _
      rw [← hu, windowSumPhi, LinearMap.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
    | succ d ih =>
      intro hd1
      obtain ⟨w, hw_eq⟩ := ih (Nat.le_of_succ_le hd1)
      let jM : Fin n := ⟨d, hd1⟩
      have hjM : jM.1 = d := rfl
      let jR : Fin n := Fin.rev jM
      have hw_mem : w.1 ∈ D.fil jM.succ := by
        rw [← dualCoannihilator_dualAnnihilator_zmod (l ^ k) (D.fil jM.succ),
          Submodule.mem_dualCoannihilator]
        intro φ hφ
        have hφ_mem : φ ∈ Dstar.fil jR.succ := by simpa [Dstar, jR, Fin.rev_rev] using hφ
        have hev := hx_ort jR.succ ⟨φ, hφ_mem⟩
        rw [hw_eq, map_add, map_sum] at hev
        have h1 : Dstar.phiStep jR.succ ⟨φ, hφ_mem⟩ (D.phiStep ⟨d, Nat.lt_succ_of_le
          (Nat.le_of_succ_le hd1)⟩ w) = φ w.1 := by
          change (tCrisDual l k n D hD).phiStep jR.succ ⟨φ, hφ_mem⟩ (D.phiStep jM.castSucc w) = _
          rw [tCrisDual_phiStep_apply, show (n : ℤ) - (jR.succ.1 : ℤ) - (jM.castSucc.1 : ℤ) = 0 by
            have hrev := Fin.val_rev jM
            rw [Fin.val_succ, Fin.val_castSucc, hjM]
            change (n : ℤ) - (((Fin.rev jM).1 + 1 : ℕ) : ℤ) - (d : ℤ) = 0
            omega, nonnegIntPow_zero, one_mul]
        have h2 : (∑ s : Fin (n + 1), Dstar.phiStep jR.succ ⟨φ, hφ_mem⟩ (if d < s.1 then D.phiStep s
          (u s) else 0)) = 0 := Finset.sum_eq_zero fun s _ ↦ by
            split_ifs with hds
            · change (tCrisDual l k n D hD).phiStep jR.succ ⟨φ, hφ_mem⟩ (D.phiStep s (u s)) = 0
              rw [tCrisDual_phiStep_apply, nonnegIntPow_neg_of_lt _ (by
                have hrev := Fin.val_rev jM
                rw [Fin.val_succ]
                change (n : ℤ) - (((Fin.rev jM).1 + 1 : ℕ) : ℤ) - (s.1 : ℤ) < 0
                omega), zero_mul]
            · exact map_zero _
        rwa [h1, h2, add_zero] at hev
      refine ⟨(l : ZMod (l ^ k)) • (⟨w.1, hw_mem⟩ : D.fil jM.succ) + u jM.succ, ?_⟩
      have hpt : ∀ s : Fin (n + 1), (if d < s.1 then D.phiStep s (u s) else 0) = (if s = jM.succ
        then D.phiStep jM.succ (u jM.succ) else 0) + (if d + 1 < s.1 then D.phiStep s (u s) else 0)
        := fun s ↦ by
        rcases eq_or_ne s jM.succ with rfl | hs
        · simp [hjM]
        · have hne : s.1 ≠ d + 1 := fun hv ↦ hs (Fin.ext (by
            rw [Fin.val_succ, hjM]
            exact hv))
          simp [hs, show (d < s.1 ↔ d + 1 < s.1) by omega]
      have hsplit : (∑ s : Fin (n + 1), if d < s.1 then D.phiStep s (u s) else 0) = D.phiStep
        jM.succ (u jM.succ) + ∑ s : Fin (n + 1), if d + 1 < s.1 then D.phiStep s (u s) else 0 := by
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcw : D.phiStep jM.castSucc w = (l : ZMod (l ^ k)) • D.phiStep jM.succ ⟨w.1, hw_mem⟩ :=
        hD.2.2.1 jM ⟨w.1, hw_mem⟩ w.2
      change x = D.phiStep jM.succ _ + _
      change x = D.phiStep jM.castSucc w + _ at hw_eq
      rw [hw_eq, hcw, hsplit, map_add, map_smul, add_assoc]
  obtain ⟨w, hw_eq⟩ := hpush n (le_refl n)
  rw [Finset.sum_eq_zero fun s _ ↦ by simp [Nat.not_lt.mpr (Nat.le_of_lt_succ s.2)],
    add_zero] at hw_eq
  have hw0 : w = 0 := Subtype.ext (injective_dualEval_zmod (l ^ k) M (LinearMap.ext fun φ ↦ by
    have hev := hx_ort 0 ⟨φ, hexh.symm ▸ Submodule.mem_top⟩
    rw [hw_eq] at hev
    change (tCrisDual l k n D hD).phiStep 0 _ (D.phiStep _ w) = 0 at hev
    rw [tCrisDual_phiStep_apply] at hev
    simpa using hev))
  rw [hw_eq, hw0, map_zero]
theorem isFilteredPhiHom_tCrisDualMap [Finite M] [Finite N] {DM : FilteredPhiModule (ZMod (l ^ k)) n
  M} {DN : FilteredPhiModule (ZMod (l ^ k)) n N} (hM : IsAdmissibleFLModule l DM) (hN :
  IsAdmissibleFLModule l DN) {f : M →ₗ[ZMod (l ^ k)] N} (hf : IsFilteredPhiHom DM DN f) :
  IsFilteredPhiHom (tCrisDual l k n DN hN) (tCrisDual l k n DM hM) (tCrisDualMap l k f) := by
  refine ⟨fun r ↦ Fin.cases (fun _ ↦ Submodule.mem_top) (fun j lam ↦ (Submodule.mem_dualAnnihilator
    _).mpr fun x hx ↦ (Submodule.mem_dualAnnihilator _).mp lam.2 (f x) (hf.1 _ ⟨x, hx⟩)) r, fun r
    lam hlamM ↦ LinearMap.ext fun y ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp hM.2.2.2 y
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (tCrisDual l k n DN hN).phiStep r lam (f (DM.phiStep s (u s))) = (tCrisDual l k n DM
      hM).phiStep r ⟨tCrisDualMap l k f lam.1, hlamM⟩ (DM.phiStep s (u s))
    rw [hf.2 s (u s) (hf.1 s (u s)), tCrisDual_phiStep_apply l k n DN hN r s lam ⟨f (u s).1, hf.1 s
      (u s)⟩, tCrisDual_phiStep_apply l k n DM hM r s ⟨tCrisDualMap l k f lam.1, hlamM⟩ (u s)]
    rfl
theorem tCrisDualMap_hom_bijective [NeZero (l ^ k)] [Finite M] [Finite N] {DM : FilteredPhiModule
  (ZMod (l ^ k)) n M} {DN : FilteredPhiModule (ZMod (l ^ k)) n N} (hM : IsAdmissibleFLModule l DM)
  (hN : IsAdmissibleFLModule l DN) : Function.Bijective (fun f : {g : M →ₗ[ZMod (l ^ k)] N //
  IsFilteredPhiHom DM DN g} ↦ (⟨tCrisDualMap l k f.1, isFilteredPhiHom_tCrisDualMap l k n hM hN f.2⟩
  : {G : Module.Dual (ZMod (l ^ k)) N →ₗ[ZMod (l ^ k)] Module.Dual (ZMod (l ^ k)) M //
  IsFilteredPhiHom (tCrisDual l k n DN hN) (tCrisDual l k n DM hM) G})) := by
  refine ⟨fun ⟨f₁, _⟩ ⟨f₂, _⟩ heq ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_), fun ⟨G, hG⟩ ↦ ?_⟩
  · have hd_eq : LinearMap.dualMap f₁ = LinearMap.dualMap f₂ := congrArg Subtype.val heq
    exact injective_dualEval_zmod (l ^ k) N (LinearMap.ext fun φ ↦ DFunLike.congr_fun
      (DFunLike.congr_fun hd_eq φ) x)
  · let fL : M →ₗ[ZMod (l ^ k)] N := (tCrisEvalEquiv l k N).symm.toLinearMap.comp
      ((LinearMap.dualMap G).comp (tCrisEvalEquiv l k M).toLinearMap)
    have hpair : ∀ (x : M) (φ : Module.Dual (ZMod (l ^ k)) N), φ (fL x) = G φ x := fun x φ ↦ by
      rw [← tCrisEvalEquiv_apply l k N (fL x) φ]
      simp [fL]
    have hfil_mem : ∀ (s : Fin (n + 1)) (x : DM.fil s), fL x.1 ∈ DN.fil s := Fin.cases (fun _ ↦
      hN.2.1.symm ▸ Submodule.mem_top) fun j x ↦ by
        rw [← dualCoannihilator_dualAnnihilator_zmod (l ^ k) (DN.fil j.succ),
          Submodule.mem_dualCoannihilator]
        intro φ hφ
        have hφ_dual : φ ∈ (tCrisDual l k n DN hN).fil (Fin.rev j).succ := by
          rwa [tCrisDual_fil, dualFiltration_succ, Fin.rev_rev]
        have hG_mem := hG.1 (Fin.rev j).succ ⟨φ, hφ_dual⟩
        rw [tCrisDual_fil, dualFiltration_succ, Fin.rev_rev, Submodule.mem_dualAnnihilator]
          at hG_mem
        exact (hpair x.1 φ).trans (hG_mem x.1 x.2)
    have hDN_dual := isAdmissibleFLModule_tCrisDual l k n DN hN
    refine ⟨⟨fL, hfil_mem, fun s x hxN ↦ injective_dualEval_zmod (l ^ k) N (LinearMap.ext fun ψ ↦
      ?_)⟩, Subtype.ext (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ hpair x φ)⟩
    obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp hDN_dual.2.2.2 ψ
    change (windowSumPhi (tCrisDual l k n DN hN) v) (fL (DM.phiStep s x)) = (windowSumPhi (tCrisDual
      l k n DN hN) v) (DN.phiStep s ⟨fL x.1, hxN⟩)
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hpair _ ((tCrisDual l k n DN hN).phiStep r (v r)), hG.2 r (v r) (hG.1 r (v r)),
      tCrisDual_phiStep_apply l k n DM hM r s ⟨G (v r).1, hG.1 r (v r)⟩ x, tCrisDual_phiStep_apply l
      k n DN hN r s (v r) ⟨fL x.1, hxN⟩, hpair x.1 (v r).1]
end
/-! ### 5. Unramified Degree-`f` Modules, Adapted Rank-3 Modules, and Artinian Deformations -/
/-- Embedding-indexed filtered `φ`-module over an unramified degree-`f` extension. -/
structure UnramifiedFLModule (R : Type*) [CommRing R] (f n : ℕ) (V : Type*) [AddCommGroup V]
    [Module R V] where
  /-- Filtration submodules `Fil^s M_e ≤ V` at each embedding `e : Fin f`. -/
  filAt : Fin f → Fin (n + 1) → Submodule R V
  /-- Divided Frobenius component `φ_{e, s} : Fil^s M_e →ₗ[R] V` landing in `M_{finRotate f e}`. -/
  phiAt : ∀ (e : Fin f) (s : Fin (n + 1)), filAt e s →ₗ[R] V
section
variable {R : Type*} [CommRing R] {f n : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
/-- Componentwise strong divisibility across all `f` unramified embeddings. -/
def IsUnramifiedStronglyDivisible (U : UnramifiedFLModule R f n V) : Prop := ∀ e : Fin f,
  IsStronglyDivisible ⟨U.filAt e, U.phiAt e⟩
/-- Total `R`-module filtered `φ`-module on `Fin f → V` associated to `U` via `finRotate f`. -/
def toTotalFLModule (U : UnramifiedFLModule R f n V) : FilteredPhiModule R n (Fin f → V) where
  fil s := ⟨⟨⟨{x : Fin f → V | ∀ e : Fin f, x e ∈ U.filAt e s}, fun ha hb e ↦ (U.filAt e s).add_mem
    (ha e) (hb e)⟩, fun e ↦ (U.filAt e s).zero_mem⟩, fun r _ hx e ↦ (U.filAt e s).smul_mem r (hx e)⟩
  phiStep s := LinearMap.pi fun e' ↦ (U.phiAt ((finRotate f).symm e') s).comp (LinearMap.codRestrict
    (U.filAt ((finRotate f).symm e') s) ((LinearMap.proj ((finRotate f).symm e')).comp
    (Submodule.subtype _)) (fun x ↦ x.2 _))
@[scoped simp] theorem mem_toTotalFLModule_fil (U : UnramifiedFLModule R f n V) (s : Fin (n + 1)) (x
  : Fin f → V) : x ∈ (toTotalFLModule U).fil s ↔ ∀ e : Fin f, x e ∈ U.filAt e s := Iff.rfl
@[scoped simp] theorem toTotalFLModule_phiStep_finRotate (U : UnramifiedFLModule R f n V) (s : Fin
  (n + 1)) (x : (toTotalFLModule U).fil s) (e : Fin f) : (toTotalFLModule U).phiStep s x (finRotate
  f e) = U.phiAt e s ⟨x.1 e, x.2 e⟩ := by
  have hdep : ∀ (e₁ e₂ : Fin f), e₁ = e₂ → ∀ (h₁ : x.1 e₁ ∈ U.filAt e₁ s) (h₂ : x.1 e₂ ∈ U.filAt e₂
    s), U.phiAt e₁ s ⟨x.1 e₁, h₁⟩ = U.phiAt e₂ s ⟨x.1 e₂, h₂⟩ := fun _ _ he _ _ ↦ by
      subst he
      rfl
  exact hdep ((finRotate f).symm (finRotate f e)) e (Equiv.symm_apply_apply (finRotate f) e) _ _
theorem isAdmissibleFLModule_toTotalFLModule {l : ℕ} (U : UnramifiedFLModule R f n V) (hAdm : ∀ e :
  Fin f, IsAdmissibleFLModule l ⟨U.filAt e, U.phiAt e⟩) : IsAdmissibleFLModule l (toTotalFLModule U)
  := by
  refine ⟨fun j _ hx e ↦ (hAdm e).1 j (hx e), eq_top_iff.mpr fun x _ e ↦ (show x e ∈ (⟨U.filAt e,
    U.phiAt e⟩ : FilteredPhiModule R n V).fil 0 from (hAdm e).2.1.symm ▸ Submodule.mem_top), fun j x
    hx0 ↦ funext fun e' ↦ (hAdm ((finRotate f).symm e')).2.2.1 j ⟨x.1 _, x.2 _⟩ (hx0 _),
    LinearMap.range_eq_top.mpr fun y ↦ ?_⟩
  have hex : ∀ e : Fin f, ∃ u : ∀ s : Fin (n + 1), U.filAt e s, windowSumPhi ⟨U.filAt e, U.phiAt e⟩
    u = y (finRotate f e) := fun e ↦ LinearMap.range_eq_top.mp (hAdm e).2.2.2 (y (finRotate f e))
  choose u hu using hex
  refine ⟨fun s ↦ ⟨fun e ↦ (u e s).1, fun e ↦ (u e s).2⟩, funext fun e' ↦ ?_⟩
  rw [← Equiv.apply_symm_apply (finRotate f) e', ← hu ((finRotate f).symm e')]
  simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finset.sum_apply, toTotalFLModule_phiStep_finRotate, Subtype.coe_eta]
end
/-- Rank-`3` filtered `φ`-module on `Fin 3 → R` with weights `w` and Frobenius matrix `P`. -/
def adaptedRank3FL {R : Type*} [CommRing R] (l : ℕ) (a : ℤ) (n : ℕ) (w : Fin 3 → ℤ)
    (P : Matrix (Fin 3) (Fin 3) R) : FilteredPhiModule R n (Fin 3 → R) where
  fil s := ⟨⟨⟨{v : Fin 3 → R | ∀ idx : Fin 3, w idx < a + (s.1 : ℤ) → v idx = 0},
    fun ha hb idx h ↦ by simp [ha idx h, hb idx h]⟩, fun _ _ ↦ rfl⟩,
    fun _ _ hx idx h ↦ by simp [hx idx h]⟩
  phiStep s := (Matrix.mulVecLin P).comp (LinearMap.pi fun idx ↦ nonnegIntPow (l : R) (w idx - (a +
    (s.1 : ℤ))) • ((LinearMap.proj idx).comp (Submodule.subtype _)))
@[scoped simp] theorem mem_adaptedRank3FL_fil {R : Type*} [CommRing R] (l : ℕ) (a : ℤ) (n : ℕ) (w :
  Fin 3 → ℤ) (P : Matrix (Fin 3) (Fin 3) R) (s : Fin (n + 1)) (v : Fin 3 → R) : v ∈ (adaptedRank3FL
  l a n w P).fil s ↔ ∀ idx : Fin 3, w idx < a + (s.1 : ℤ) → v idx = 0 := Iff.rfl
theorem isAdmissibleFLModule_adaptedRank3FL {R : Type*} [CommRing R] {l : ℕ} {a : ℤ} {n : ℕ} {w :
  Fin 3 → ℤ} {P : Matrix (Fin 3) (Fin 3) R} (hw : IsStrictlyIncreasing3 w) (ha : a ≤ w 0) (hb : w 2
  ≤ a + (n : ℤ)) (hinv : ∃ Q : Matrix (Fin 3) (Fin 3) R, P * Q = 1) : IsAdmissibleFLModule l
  (adaptedRank3FL l a n w P) := by
  have h01 := hw.1
  have h12 := hw.2
  have hbnd : ∀ idx : Fin 3, a ≤ w idx ∧ w idx ≤ a + (n : ℤ) := fun idx ↦ by
    fin_cases idx
    · simpa using (⟨ha, by omega⟩ : a ≤ w 0 ∧ w 0 ≤ a + (n : ℤ))
    · simpa using (⟨by omega, by omega⟩ : a ≤ w 1 ∧ w 1 ≤ a + (n : ℤ))
    · simpa using (⟨by omega, hb⟩ : a ≤ w 2 ∧ w 2 ≤ a + (n : ℤ))
  refine ⟨fun j _ hv idx hlt ↦ hv idx (by
      rw [Fin.val_castSucc] at hlt
      rw [Fin.val_succ]
      omega),
    eq_top_iff.mpr fun _ _ idx hlt ↦ absurd hlt (not_lt.mpr (by simpa using (hbnd idx).1)),
    fun j x hx0 ↦ ?_, LinearMap.range_eq_top.mpr fun y ↦ ?_⟩
  · change P.mulVec (fun idx ↦ nonnegIntPow (l : R) (w idx - (a + (j.castSucc.1 : ℤ))) * x.1 idx) =
      (l : R) • P.mulVec (fun idx ↦ nonnegIntPow (l : R) (w idx - (a + (j.succ.1 : ℤ))) * x.1 idx)
    rw [← Matrix.mulVec_smul]
    congr 1
    funext idx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show w idx - (a + (j.castSucc.1 : ℤ)) = w idx - (a + (j.succ.1 : ℤ)) + 1 by
      rw [Fin.val_succ, Fin.val_castSucc]
      omega]
    by_cases hle : 0 ≤ w idx - (a + (j.succ.1 : ℤ))
    · rw [nonnegIntPow_add_one_of_nonneg _ hle, mul_assoc]
    · rw [x.2 idx (by omega), mul_zero, mul_zero, mul_zero]
  · obtain ⟨Q, hPQ⟩ := hinv
    have hv : Q.mulVec y = ∑ idx : Fin 3, (Q.mulVec y idx) • Pi.single idx 1 :=
      funext fun i ↦ by simp [Pi.single_apply]
    have hy_eq : y = ∑ idx : Fin 3, (Q.mulVec y idx) • P.mulVec (Pi.single idx 1) := by
      have hpv := congrArg (Matrix.mulVecLin P) hv
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec, map_sum,
        LinearMap.map_smul] at hpv
      exact hpv
    let Rng := LinearMap.range (windowSumPhi (adaptedRank3FL l a n w P))
    rw [hy_eq]
    refine Rng.sum_mem fun idx _ ↦ Rng.smul_mem _ ?_
    obtain ⟨m, hm⟩ := Int.le.dest (hbnd idx).1
    let sIdx : Fin (n + 1) := ⟨m, by
      have h2 := (hbnd idx).2
      omega⟩
    have hes : Pi.single (M := fun _ : Fin 3 ↦ R) idx 1 ∈ (adaptedRank3FL l a n w P).fil sIdx := fun
      t hwt ↦ Pi.single_eq_of_ne (fun hti ↦ by
        have hw_eq := congrArg w hti
        change w t < a + (m : ℤ) at hwt
        omega) 1
    refine ⟨Pi.single (M := fun t ↦ ↥((adaptedRank3FL l a n w P).fil t)) sIdx ⟨Pi.single (M := fun _
      : Fin 3 ↦ R) idx 1, hes⟩, ?_⟩
    rw [windowSumPhi_single]
    change P.mulVec (fun t ↦ nonnegIntPow (l : R) (w t - (a + (sIdx.1 : ℤ))) * Pi.single (M := fun _
      : Fin 3 ↦ R) idx 1 t) = P.mulVec (Pi.single (M := fun _ : Fin 3 ↦ R) idx 1)
    congr 1
    funext t
    by_cases hti : t = idx
    · subst hti
      rw [show w t - (a + (sIdx.1 : ℤ)) = 0 by
        change w t - (a + (m : ℤ)) = 0
        omega, nonnegIntPow_zero, one_mul]
    · rw [Pi.single_eq_of_ne hti, mul_zero]
/-- Scalar restriction of a filtered `φ`-module from an `R`-algebra `A` to `R`. -/
def restrictScalarsFL (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} {M :
  Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] (D : FilteredPhiModule
    A n M) : FilteredPhiModule R n M where
  fil s := (D.fil s).restrictScalars R
  phiStep s := ⟨⟨fun x ↦ D.phiStep s ⟨x.1, x.2⟩, fun x y ↦ map_add (D.phiStep s) ⟨x.1, x.2⟩ ⟨y.1,
    y.2⟩⟩, fun r x ↦ by
      have hsub : (⟨r • x.1, ((D.fil s).restrictScalars R).smul_mem r x.2⟩ : D.fil s) = (algebraMap
        R A r) • ⟨x.1, x.2⟩ := Subtype.ext (algebraMap_smul A r x.1).symm
      change D.phiStep s ⟨r • x.1, _⟩ = r • D.phiStep s ⟨x.1, x.2⟩
      rw [hsub, map_smul, algebraMap_smul]⟩
theorem isAdmissibleFLModule_restrictScalarsFL (R : Type*) [CommRing R] {A : Type*} [CommRing A]
  [Algebra R A] {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {l : ℕ} {D : FilteredPhiModule A n M} (hD : IsAdmissibleFLModule l D) : IsAdmissibleFLModule l
  (restrictScalarsFL R D) := by
  refine ⟨fun j _ hx ↦ hD.1 j hx, eq_top_iff.mpr fun x _ ↦ (show x ∈ D.fil 0 from hD.2.1.symm ▸
    Submodule.mem_top), fun j x hx0 ↦ ?_, LinearMap.range_eq_top.mpr fun y ↦ ?_⟩
  · change D.phiStep j.castSucc ⟨x.1, hx0⟩ = (l : R) • D.phiStep j.succ ⟨x.1, x.2⟩
    rw [hD.2.2.1 j ⟨x.1, x.2⟩ hx0, ← algebraMap_smul A (l : R)]
    simp
  · obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp hD.2.2.2 y
    refine ⟨fun s ↦ ⟨(u s).1, (u s).2⟩, ?_⟩
    simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
/-- Base-change / torsion-tower reduction of `adaptedRank3FL` along `π : A →+* B`. -/
def mapAdaptedRank3FL {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) (l : ℕ) (a : ℤ) (n : ℕ)
  (w : Fin 3 → ℤ) (P : Matrix (Fin 3) (Fin 3) A) : FilteredPhiModule B n (Fin 3 → B) :=
  adaptedRank3FL l a n w (P.map π)
theorem isAdmissibleFLModule_mapAdaptedRank3FL {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
  {l : ℕ} {a : ℤ} {n : ℕ} {w : Fin 3 → ℤ} {P : Matrix (Fin 3) (Fin 3) A} (hw : IsStrictlyIncreasing3
  w) (ha : a ≤ w 0) (hb : w 2 ≤ a + (n : ℤ)) (hinv : ∃ Q : Matrix (Fin 3) (Fin 3) A, P * Q = 1) :
  IsAdmissibleFLModule l (mapAdaptedRank3FL π l a n w P) := by
  obtain ⟨Q, hPQ⟩ := hinv
  exact isAdmissibleFLModule_adaptedRank3FL hw ha hb
    ⟨Q.map π, by rw [← Matrix.map_mul, hPQ, Matrix.map_one π (map_zero π) (map_one π)]⟩
/-- Square-zero Artinian deformation matrix `P(I + ε Y)` over `TrivSqZeroExt R R`. -/
def sqZeroDeformMatrix3 {R : Type*} [CommRing R] (P Y : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3)
  (Fin 3) (TrivSqZeroExt R R) := P.map (TrivSqZeroExt.inlHom R R) * (1 + Matrix.of fun r s ↦
  TrivSqZeroExt.inr (Y r s))
theorem sqZeroDeformMatrix3_rightInv {R : Type*} [CommRing R] {P : Matrix (Fin 3) (Fin 3) R} (Y :
  Matrix (Fin 3) (Fin 3) R) (hinv : ∃ Q : Matrix (Fin 3) (Fin 3) R, P * Q = 1) : ∃ Q' : Matrix (Fin
  3) (Fin 3) (TrivSqZeroExt R R), sqZeroDeformMatrix3 P Y * Q' = 1 := by
  obtain ⟨Q, hPQ⟩ := hinv
  let E : Matrix (Fin 3) (Fin 3) (TrivSqZeroExt R R) := Matrix.of fun r s ↦ TrivSqZeroExt.inr (Y r
    s)
  have hE2 : E * E = 0 := Matrix.ext fun r s ↦ by simp [E, Matrix.mul_apply]
  have h1E : (1 + E) * (1 - E) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hE2, sub_zero, sub_add_cancel]
  have hPQ' : P.map (TrivSqZeroExt.inlHom R R) * Q.map (TrivSqZeroExt.inlHom R R) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨(1 - E) * Q.map (TrivSqZeroExt.inlHom R R), ?_⟩
  rw [show sqZeroDeformMatrix3 P Y * ((1 - E) * Q.map (TrivSqZeroExt.inlHom R R)) = P.map
    (TrivSqZeroExt.inlHom R R) * ((1 + E) * (1 - E)) * Q.map (TrivSqZeroExt.inlHom R R) by
    simp [sqZeroDeformMatrix3, E, Matrix.mul_assoc], h1E, Matrix.mul_one, hPQ']
/-- Square-zero Artinian rank-`3` deformation viewed as an `R`-module Fontaine–Laffaille object. -/
def sqZeroDeformRank3FL {R : Type*} [CommRing R] (l : ℕ) (a : ℤ) (n : ℕ) (w : Fin 3 → ℤ) (P Y :
  Matrix (Fin 3) (Fin 3) R) : FilteredPhiModule R n (Fin 3 → TrivSqZeroExt R R) := restrictScalarsFL
  R (adaptedRank3FL l a n w (sqZeroDeformMatrix3 P Y))
theorem isAdmissibleFLModule_sqZeroDeformRank3FL {R : Type*} [CommRing R] {l : ℕ} {a : ℤ} {n : ℕ} {w
  : Fin 3 → ℤ} {P : Matrix (Fin 3) (Fin 3) R} (Y : Matrix (Fin 3) (Fin 3) R) (hw :
  IsStrictlyIncreasing3 w) (ha : a ≤ w 0) (hb : w 2 ≤ a + (n : ℤ)) (hinv : ∃ Q : Matrix (Fin 3) (Fin
  3) R, P * Q = 1) : IsAdmissibleFLModule l (sqZeroDeformRank3FL l a n w P Y) :=
  isAdmissibleFLModule_restrictScalarsFL R (isAdmissibleFLModule_adaptedRank3FL hw ha hb
  (sqZeroDeformMatrix3_rightInv Y hinv))
/-- Special-fiber augmentation `LinearMap` on `Fin 3 → TrivSqZeroExt R R`. -/
def sqZeroAugLin (R : Type*) [CommRing R] : (Fin 3 → TrivSqZeroExt R R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.pi fun idx ↦ (TrivSqZeroExt.fstHom R R R).toLinearMap.comp (LinearMap.proj idx)
theorem isFilteredPhiHom_sqZeroAugLin {R : Type*} [CommRing R] (l : ℕ) (a : ℤ) (n : ℕ) (w : Fin 3 →
  ℤ) (P Y : Matrix (Fin 3) (Fin 3) R) : IsFilteredPhiHom (sqZeroDeformRank3FL l a n w P Y)
  (adaptedRank3FL l a n w P) (sqZeroAugLin R) ∧ Function.Surjective (sqZeroAugLin R) := by
  have hmat : ∀ r idx, ((sqZeroDeformMatrix3 P Y) r idx).fst = P r idx := fun r idx ↦ by
    fin_cases idx
    · simp [sqZeroDeformMatrix3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [sqZeroDeformMatrix3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [sqZeroDeformMatrix3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨fun s x idx hlt ↦ ?_, fun s x _ ↦ funext fun r ↦ ?_⟩, fun v ↦ ⟨fun idx ↦
    TrivSqZeroExt.inl (v idx), funext fun _ ↦ rfl⟩⟩
  · exact congrArg TrivSqZeroExt.fst (x.2 idx hlt)
  · let zVec : Fin 3 → TrivSqZeroExt R R := fun idx ↦ nonnegIntPow (l : TrivSqZeroExt R R) (w idx -
      (a + (s.1 : ℤ))) * x.1 idx
    change ((sqZeroDeformMatrix3 P Y).mulVec zVec r).fst = P.mulVec (fun idx ↦ nonnegIntPow (l : R)
      (w idx - (a + (s.1 : ℤ))) * (x.1 idx).fst) r
    simp only [zVec, Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, hmat]
    exact Finset.sum_congr rfl fun idx _ ↦ Int.casesOn (w idx - (a + (s.1 : ℤ))) (fun _ ↦ by simp
      [nonnegIntPow]) (fun _ ↦ rfl)
/-! ### 6. Closed Ground Instances at `ℓ = 5` and `ℓ = 7`, Rank `1 + 2 = 3`, and Counterexample -/
/-- Lower-triangular non-diagonal shear matrix over `ZMod 5`. -/
def shearMatFive : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.of ![![1, 0, 0], ![2, 1, 0], ![1, 3,
  1]]
theorem shearMatFive_rightInv : ∃ Q : Matrix (Fin 3) (Fin 3) (ZMod 5), shearMatFive * Q = 1 :=
  ⟨Matrix.of ![![1, 0, 0], ![3, 1, 0], ![0, 2, 1]], by decide⟩
/-- Closed admissible rank-`3` Fontaine–Laffaille module at `ℓ = 5`, `n = 3`. -/
def flShearFive : FilteredPhiModule (ZMod 5) 3 (Fin 3 → ZMod 5) := adaptedRank3FL 5 0 3
  weightsStdFive shearMatFive
theorem isAdmissibleFLModule_flShearFive : IsAdmissibleFLModule 5 flShearFive ∧ IsDecreasingFil
  flShearFive ∧ IsExhaustiveFil flShearFive := by
  have h : IsAdmissibleFLModule 5 flShearFive := isAdmissibleFLModule_adaptedRank3FL
    weightsStdFive_admissible.1 (by decide) (by decide) shearMatFive_rightInv
  exact ⟨h, h.1, h.2.1⟩
/-- Rank-`1` subobject at weight `2` over `ZMod 5` on `[0, 3]`. -/
def flRank1SubFive : FilteredPhiModule (ZMod 5) 3 (ZMod 5) where
  fil s := if s.1 ≤ 2 then ⊤ else ⊥
  phiStep s := nonnegIntPow (5 : ZMod 5) (2 - (s.1 : ℤ)) • (if s.1 ≤ 2 then ⊤ else ⊥ : Submodule
    (ZMod 5) (ZMod 5)).subtype
theorem isAdmissibleFLModule_flRank1SubFive : IsAdmissibleFLModule 5 flRank1SubFive ∧
  IsDividedFrobCompatible 5 flRank1SubFive ∧ IsStronglyDivisible flRank1SubFive := by
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hadm : IsAdmissibleFLModule 5 flRank1SubFive := by
    refine ⟨fun j _ _ ↦ by simp [flRank1SubFive, Nat.le_of_lt_succ j.2], rfl, fun j x _ ↦ ?_,
      LinearMap.range_eq_top.mpr fun c ↦ ⟨Pi.single (M := fun s ↦ ↥(flRank1SubFive.fil s)) 2 ⟨c,
        Submodule.mem_top⟩, (windowSumPhi_single flRank1SubFive 2 _).trans (one_smul (ZMod 5) c)⟩⟩
    change nonnegIntPow (5 : ZMod 5) (2 - (j.castSucc.1 : ℤ)) • x.1 = (5 : ZMod 5) • (nonnegIntPow
      (5 : ZMod 5) (2 - (j.succ.1 : ℤ)) • x.1)
    rw [h5z, zero_smul]
    fin_cases j
    · simp [nonnegIntPow]
    · simp [nonnegIntPow]
    · exact smul_eq_zero_of_right _ ((Submodule.mem_bot (R := ZMod 5)).mp x.2)
  exact ⟨hadm, hadm.2.2.1, hadm.2.2.2⟩
/-- Inclusion `LinearMap` `ZMod 5 →ₗ[ZMod 5] (Fin 3 → ZMod 5)` (`c ↦ Pi.single 2 c`). -/
def flSubInclFive : ZMod 5 →ₗ[ZMod 5] (Fin 3 → ZMod 5) := LinearMap.single (ZMod 5) (fun _ : Fin 3 ↦
  ZMod 5) 2
theorem isFilteredPhiHom_flSubInclFive : IsFilteredPhiHom flRank1SubFive flShearFive flSubInclFive ∧
  Function.Injective flSubInclFive := by
  refine ⟨⟨fun s x idx hlt ↦ ?_, fun s x _ ↦ funext fun idx ↦ ?_⟩,
    fun _ _ hab ↦ by simpa [flSubInclFive] using congrFun hab 2⟩
  · fin_cases idx
    · rfl
    · rfl
    · have hs2 : ¬ s.1 ≤ 2 := by
        simp only [Fin.reduceFinMk, weightsStdFive, Matrix.cons_val, zero_add] at hlt
        omega
      have hm : x.1 ∈ (if s.1 ≤ 2 then ⊤ else ⊥ : Submodule (ZMod 5) (ZMod 5)) := x.2
      have hx0 : x.1 = 0 := by simpa [hs2] using hm
      change Pi.single (M := fun _ : Fin 3 ↦ ZMod 5) 2 x.1 2 = 0
      simp [hx0]
  · change flSubInclFive (nonnegIntPow (5 : ZMod 5) (2 - (s.1 : ℤ)) • x.1) idx = shearMatFive.mulVec
      (fun j ↦ nonnegIntPow (5 : ZMod 5) (weightsStdFive j - (0 + (s.1 : ℤ))) * flSubInclFive x.1 j)
      idx
    simp only [flSubInclFive, shearMatFive, weightsStdFive, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, LinearMap.single_apply, smul_eq_mul, zero_add]
    fin_cases idx
    · simp
    · simp
    · simp
/-- Rank-`2` shear quotient module constructed via `cokerFLModule` over `ZMod 5`. -/
noncomputable def flRank2QuotFive : FilteredPhiModule (ZMod 5) 3 ((Fin 3 → ZMod 5) ⧸ LinearMap.range
  flSubInclFive) := cokerFLModule flSubInclFive isFilteredPhiHom_flSubInclFive.1
  (isStrictFilteredHom_of_admissible (k := 1) (by decide) isAdmissibleFLModule_flRank1SubFive.1
  isAdmissibleFLModule_flShearFive.1 isFilteredPhiHom_flSubInclFive.1)
theorem isShortExactFL_flSubQuotFive : IsAdmissibleFLModule 5 flRank2QuotFive ∧ IsFilteredPhiHom
  flShearFive flRank2QuotFive (LinearMap.range flSubInclFive).mkQ ∧ IsShortExactFL flSubInclFive
  (LinearMap.range flSubInclFive).mkQ := ⟨isAdmissibleFLModule_cokerFLModule
  isAdmissibleFLModule_flShearFive.1 flSubInclFive _ _, isFilteredPhiHom_coker_mkQ flSubInclFive _
  _, isFilteredPhiHom_flSubInclFive.2, (Submodule.ker_mkQ _).symm, Submodule.mkQ_surjective _⟩
/-- Closed quadratic unramified `UnramifiedFLModule` at `ℓ = 7`, `k = 2` (`ZMod 49`), `f = 2`. -/
def unramQuadSeven : UnramifiedFLModule (ZMod 49) 2 5 (Fin 3 → ZMod 49) where
  filAt _ := (adaptedRank3FL 7 0 5 weightsQuadSeven (1 : Matrix (Fin 3) (Fin 3) (ZMod 49))).fil
  phiAt e := if e = 0 then (adaptedRank3FL 7 0 5 weightsQuadSeven (Matrix.of ![![1, 0, 0], ![3, 1,
    0], ![2, 5, 1]] : Matrix (Fin 3) (Fin 3) (ZMod 49))).phiStep else (adaptedRank3FL 7 0 5
    weightsQuadSeven (1 : Matrix (Fin 3) (Fin 3) (ZMod 49))).phiStep
/-- Total filtered `φ`-module of `unramQuadSeven` on `Fin 2 → Fin 3 → ZMod 49`. -/
def flQuadSevenTotal : FilteredPhiModule (ZMod 49) 5 (Fin 2 → Fin 3 → ZMod 49) := toTotalFLModule
  unramQuadSeven
/-- Second closed `UnramifiedFLModule` ground instance: degree `f = 3` at `ℓ = 5`, `k = 1`. -/
def unramCubicFive : UnramifiedFLModule (ZMod 5) 3 3 (Fin 3 → ZMod 5) where
  filAt _ := flShearFive.fil
  phiAt _ := flShearFive.phiStep
theorem isAdmissibleFLModule_flQuadSevenTotal : IsAdmissibleFLModule 7 flQuadSevenTotal ∧
  IsUnramifiedStronglyDivisible unramQuadSeven ∧ IsUnramifiedStronglyDivisible unramCubicFive := by
  have hAdm7 : ∀ e : Fin 2, IsAdmissibleFLModule 7 ⟨unramQuadSeven.filAt e, unramQuadSeven.phiAt e⟩
    := fun e ↦ by
    fin_cases e
    · exact isAdmissibleFLModule_adaptedRank3FL (a := 0) (n := 5) weightsQuadSeven_admissible.1
        (by decide) (by decide) ⟨Matrix.of ![![1, 0, 0], ![46, 1, 0], ![13, 44, 1]], by decide⟩
    · exact isAdmissibleFLModule_adaptedRank3FL (a := 0) (n := 5) weightsQuadSeven_admissible.1 (by
        decide) (by decide) ⟨1, Matrix.mul_one 1⟩
  exact ⟨isAdmissibleFLModule_toTotalFLModule unramQuadSeven hAdm7, fun e ↦ (hAdm7 e).2.2.2, fun _ ↦
    isAdmissibleFLModule_flShearFive.1.2.2.2⟩
/-- Non-strongly-divisible filtered `φ`-module over `ZMod 5` (`phiStep = 0`). -/
def flNonDivFive : FilteredPhiModule (ZMod 5) 3 (ZMod 5) where
  fil s := Fin.cases ⊤ (fun _ ↦ ⊥) s
  phiStep _ := 0
theorem isFilteredPhiHom_flNonDivFive : IsFilteredPhiHom flNonDivFive flRank1SubFive LinearMap.id ∧
  IsDecreasingFil flNonDivFive ∧ IsExhaustiveFil flNonDivFive := by
  refine ⟨⟨fun s x ↦ ?_, fun s x hxN ↦ ?_⟩, fun j _ hx ↦ ((Submodule.mem_bot (R := ZMod 5)).mp
    hx).symm ▸ Submodule.zero_mem _, rfl⟩
  · cases s using Fin.cases with
    | zero => exact Submodule.mem_top
    | succ _ => exact ((Submodule.mem_bot (R := ZMod 5)).mp x.2).symm ▸ Submodule.zero_mem _
  · change (0 : ZMod 5) = flRank1SubFive.phiStep s ⟨x.1, hxN⟩
    symm
    cases s using Fin.cases with
    | zero =>
      rw [show flRank1SubFive.phiStep 0 ⟨x.1, hxN⟩ = ((5 : ZMod 5) ^ 2) • x.1 from rfl,
        (by decide : (5 : ZMod 5) = 0)]
      simp
    | succ j =>
      rw [show (⟨x.1, hxN⟩ : flRank1SubFive.fil j.succ) = 0 from Subtype.ext ((Submodule.mem_bot (R
        := ZMod 5)).mp x.2), map_zero]
theorem not_isStrictFilteredHom_flNonDivFive : ¬ IsStronglyDivisible flNonDivFive ∧ ¬
  IsStrictFilteredHom flNonDivFive flRank1SubFive LinearMap.id := by
  refine ⟨fun hdiv ↦ ?_, fun hstr ↦ ?_⟩
  · have hbot : LinearMap.range (windowSumPhi flNonDivFive) = ⊥ := (Submodule.eq_bot_iff _).mpr (by
      rintro _ ⟨u, rfl⟩
      simp only [windowSumPhi, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl)
    exact absurd ((Submodule.mem_bot (R := ZMod 5)).mp ((SetLike.ext_iff.mp (hdiv.symm.trans hbot)
      (1 : ZMod 5)).mp Submodule.mem_top)) (by decide)
  · have h2 := hstr 2
    rw [show flNonDivFive.fil 2 = ⊥ from rfl, Submodule.map_bot] at h2
    exact absurd ((Submodule.mem_bot (R := ZMod 5)).mp ((SetLike.ext_iff.mp h2.symm (1 : ZMod 5)).mp
      ⟨Submodule.mem_top, 1, rfl⟩)) (by decide)
end NumberTheory.GaloisDeformation.FilteredModDual3
