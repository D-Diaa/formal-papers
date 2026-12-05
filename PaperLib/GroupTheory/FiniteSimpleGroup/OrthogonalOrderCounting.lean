module

public import PaperLib.Analysis.QCalculus.OmegaProductBounds
public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.OrthogonalSubspaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.SymplecticSubspaces
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoTransitivity
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticCounting
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant

/-!
# Order of Finite Orthogonal Groups and Nondegenerate Subspace Enumeration

Exact cardinality formulas for finite orthogonal groups $\mathrm{O}(Q)$ and for the sets of
nondegenerate $e$-dimensional orthogonal subspaces of fixed Witt sign $\sigma \in \{+, -\}$ over
finite fields of arbitrary characteristic, proved under standard Lean axioms.
-/

public section

namespace QuadraticForm

open TauCeti

section CountingHelpersCore
open Aschbacher
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma polarBilin_nondegenerate_of_equiv {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (h₁ : Q₁.polarBilin.Nondegenerate)
    (e : Q₁.IsometryEquiv Q₂) : Q₂.polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.isSymm_polarBilin Q₂).isRefl
    ).mpr fun x hx ↦ e.symm.injective <| (map_zero e.symm).symm ▸ h₁.1 (e.symm x) fun y ↦ by
      have h0 := hx (e y); rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        ← e.apply_symm_apply x, ← map_add, e.map_app, e.map_app, e.map_app] at h0

private lemma polarBilin_apply_of_mem_orthogonalSubgroup {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ orthogonalSubgroup Q) (x y : V) : Q.polarBilin (g x) (g y) = Q.polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add,
    (mem_orthogonalSubgroup_iff Q).mp hg]

private lemma two_ne_zero_of_odd_polar' [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hodd : Odd (Module.finrank K V)) : (2 : K) ≠ 0 := fun h0 ↦
  let _ : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h0
  Nat.not_odd_iff_even.mpr (even_finrank_of_polarBilin_nondegenerate hQ) hodd

private lemma polar_self_eq_zero_of_eq_zero {Q : QuadraticForm K V} {v : V} (hv : Q v = 0) :
    Q.polarBilin v v = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hv, smul_zero]

private lemma quad_add_smul_of_eq_zero (Q : QuadraticForm K V) {v : V} (hv : Q v = 0) (u : V)
    (c : K) : Q (u + c • v) = Q u + c * Q.polarBilin u v := by
  rw [QuadraticMap.map_add Q, Q.map_smul, smul_eq_mul, hv, mul_zero, add_zero,
    QuadraticMap.polar_smul_right, smul_eq_mul, QuadraticMap.polarBilin_apply_apply]

private lemma quad_sub_smul_of_eq_zero (Q : QuadraticForm K V) {v : V} (hv : Q v = 0) (u : V)
    (c : K) : Q (u - c • v) = Q u - c * Q.polarBilin u v := by
  rw [sub_eq_add_neg, ← neg_smul, quad_add_smul_of_eq_zero Q hv, neg_mul, ← sub_eq_add_neg]

private lemma exists_hyperbolicPartner {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {v : V} (hv0 : v ≠ 0) (hQv : Q v = 0) : ∃ w : V, Q w = 0 ∧ Q.polarBilin v w = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : V, Q.polarBilin v u ≠ 0 := by
    by_contra h; exact hv0 (hQ.1 v fun u ↦ Classical.not_not.mp fun h0 ↦ h ⟨u, h0⟩)
  let u' := (Q.polarBilin v u)⁻¹ • u
  have hvu : Q.polarBilin v u' = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  exact ⟨u' - Q u' • v,
    by rw [quad_sub_smul_of_eq_zero Q hQv, (QuadraticMap.isSymm_polarBilin Q).eq _ v, hvu]; ring,
    by rw [map_sub, hvu, map_smul, smul_eq_mul, polar_self_eq_zero_of_eq_zero hQv, mul_zero,
      sub_zero]⟩

end CountingHelpersCore

/-! ### 3. Order of `O(Q)` and nondegenerate subspace counting (`[prop:pA(c)]`) -/

section Counting
open Aschbacher TauCeti.QuadraticMap QCalculus
open LinearMap (BilinForm)

section CountingHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma signFinrank0 [FiniteDimensional K V] (Q : QuadraticForm K V)
    (h0 : Module.finrank K V = 0) : Q.orthogonalSign = .plus := by
  have := Module.finrank_zero_iff.mp h0; rw [orthogonalSign_eq_plus_iff_of_even ⟨0, by omega⟩,
    h0, Nat.zero_div]; exact ⟨⟨LinearEquiv.ofSubsingleton V _,
      fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩⟩

private noncomputable def hypSpanEquiv {Q : QuadraticForm K V} {v w : V} (hv : Q v = 0)
    (hw : Q w = 0) (hvw : Q.polarBilin v w = 1) :
    (hyperbolicPlane K).IsometryEquiv (Q.restrict (Submodule.span K ({v, w} : Set V))) :=
  have hpa (a b : K) : Q.polarBilin (a • v + b • w) w = a := by
    simp [map_add, map_smul, hvw, polar_self_eq_zero_of_eq_zero hw]
  have hpb (a b : K) : Q.polarBilin v (a • v + b • w) = b := by
    simp [map_add, map_smul, hvw, polar_self_eq_zero_of_eq_zero hv]
  ⟨{ toFun x := x 0 • ⟨v, Submodule.subset_span (Set.mem_insert v {w})⟩ +
       x 1 • ⟨w, Submodule.subset_span (Set.mem_insert_of_mem v rfl)⟩
     invFun u := ![Q.polarBilin u.1 w, Q.polarBilin v u.1]
     map_add' _ _ := Subtype.ext (by dsimp; module)
     map_smul' _ _ := Subtype.ext (by dsimp; module)
     left_inv x := by ext i; fin_cases i <;> [exact hpa _ _; exact hpb _ _]
     right_inv u := Subtype.ext <| by
       obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
       change Q.polarBilin u.1 w • v + Q.polarBilin v u.1 • w = u.1; rw [← hab, hpa, hpb] },
  fun x ↦ by
    rw [QuadraticMap.restrict_apply, hyperbolicPlane_apply]; change Q (x 0 • v + x 1 • w) = _
    rw [quad_add_smul_of_eq_zero Q hw, Q.map_smul, smul_eq_mul, hv, mul_zero, zero_add,
      map_smul, LinearMap.smul_apply, smul_eq_mul, hvw, mul_one, mul_comm]⟩

private lemma signHypPlane : (hyperbolicPlane K).orthogonalSign = .plus := by
  rw [orthogonalSign_congr (⟨(LinearEquiv.funUnique (Fin 1) K (Fin 2 → K)).symm, fun _ ↦ by
    simp [hyperbolicPi_apply, hyperbolicPlane_apply]⟩ :
    (hyperbolicPlane K).IsometryEquiv (hyperbolicPi K 1)), orthogonalSign_hyperbolicPi]
end CountingHelpers
/-- Any finite-dimensional polar-nondegenerate quadratic space over a finite field `K` with
`3 ≤ dim V` or `(dim V = 2 ∧ Q.orthogonalSign = .plus)` contains a hyperbolic pair `(v, w)`. -/
theorem exists_hyperbolicPair {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (hd : 3 ≤ Module.finrank K V ∨ (Module.finrank K V = 2 ∧ Q.orthogonalSign = .plus)) :
    ∃ v w : V, v ≠ 0 ∧ Q v = 0 ∧ Q w = 0 ∧ Q.polarBilin v w = 1 := by
  let _ : Finite V := Module.finite_of_finite K
  have hnt : Nontrivial {v : V // Q v = 0} := Finite.one_lt_card_iff_nontrivial.mp <| by
    rcases Nat.even_or_odd' (Module.finrank K V) with ⟨m, hm | hm⟩
    · have hm1 : 1 ≤ m := by rcases hd with _ | _ <;> omega
      set q : ℤ := (Nat.card K : ℤ); have := Finite.one_lt_card (α := K)
      exact_mod_cast (by
        rw [natCard_preimage_zero_even_int hQ hm1 hm]; rcases eq_or_lt_of_le hm1 with rfl | hm2
        · rw [show Q.orthogonalSign = .plus by rcases hd with _ | ⟨_, s⟩ <;> [omega; exact s]]
          norm_num; omega
        · have := (by nlinarith : q + 1 ≤ q ^ 2).trans (pow_le_pow_right₀ (by omega) hm2)
          have : -1 ≤ Q.orthogonalSign.intVal := by cases Q.orthogonalSign <;> simp
          have : q ^ (2 * m - 1) = q ^ m * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
          nlinarith [one_le_pow₀ (by omega : (1 : ℤ) ≤ q) (n := m - 1), mul_nonneg (mul_nonneg
            (by omega : 0 ≤ 1 + Q.orthogonalSign.intVal) (by omega : 0 ≤ q - 1))
            (by positivity : 0 ≤ q ^ (m - 1))] : (1 : ℤ) < Nat.card {v : V // Q v = 0})
    · let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_odd_polar' hQ ⟨m, hm⟩)
      rw [natCard_preimage_zero_odd hQ hm]
      exact one_lt_pow₀ Finite.one_lt_card (by rcases hd with _ | _ <;> omega)
  obtain ⟨⟨v, hv0⟩, hvne⟩ := exists_ne (⟨0, map_zero Q⟩ : {v : V // Q v = 0})
  let hvn : v ≠ 0 := fun h ↦ hvne (Subtype.ext h)
  exact let ⟨w, hw0, hvw⟩ := exists_hyperbolicPartner hQ hvn hv0; ⟨v, w, hvn, hv0, hw0, hvw⟩

/-- For any nonzero isotropic vector `v`, the set of hyperbolic partners `{w | Q w = 0 ∧
Q.polarBilin v w = 1}` has cardinality `(Nat.card K) ^ (dim V - 2)`. -/
theorem natCard_hyperbolicPartner_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {v : V} (hv0 : v ≠ 0) (hQv : Q v = 0) :
    Nat.card {w : V // Q w = 0 ∧ Q.polarBilin v w = 1} =
      Nat.card K ^ (Module.finrank K V - 2) := by
  obtain ⟨w₀, hw0, hvw0⟩ := exists_hyperbolicPartner hQ hv0 hQv
  have hvv := polar_self_eq_zero_of_eq_zero hQv; have hww := polar_self_eq_zero_of_eq_zero hw0
  have hwv0 : Q.polarBilin w₀ v = 1 := (QuadraticMap.isSymm_polarBilin Q).eq w₀ v ▸ hvw0
  let H := Submodule.span K ({v, w₀} : Set V); let W := BilinForm.orthogonal Q.polarBilin H
  have horth (x : V) (hx : x ∈ H) (z : W) : Q.polarBilin x z.1 = 0 :=
    (QuadraticMap.isSymm_polarBilin Q).eq z.1 x ▸ BilinForm.mem_orthogonal_iff.mp z.2 x hx
  have hvz (z : W) := horth v (Submodule.subset_span (by simp)) z
  have hwz (z : W) := horth w₀ (Submodule.subset_span (by simp)) z
  let eqv : W ≃ {w : V // Q w = 0 ∧ Q.polarBilin v w = 1} :=
    { toFun z := ⟨w₀ + z.1 - Q z.1 • v, by
        rw [quad_sub_smul_of_eq_zero Q hQv, QuadraticMap.map_add Q, hw0, zero_add,
          ← QuadraticMap.polarBilin_apply_apply, hwz z, add_zero, map_add, LinearMap.add_apply,
          hwv0, (QuadraticMap.isSymm_polarBilin Q).eq z.1 v, hvz z]; ring,
        by simp only [map_sub, map_add, map_smul, smul_eq_mul, hvw0, hvz z, hvv]; ring⟩
      invFun w := ⟨w.1 - w₀ - Q.polarBilin w₀ w.1 • v, BilinForm.mem_orthogonal_iff.mpr fun _ h ↦
        by obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp h; simp only [map_add, map_sub,
          map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w.2.2, hvw0, hvv,
          hwv0, hww]; ring⟩
      left_inv z := Subtype.ext <| by
        change _ - _ - Q.polarBilin w₀ _ • v = z.1
        rw [show Q.polarBilin w₀ (w₀ + z.1 - Q z.1 • v) = -Q z.1 by
          simp only [map_sub, map_add, map_smul, smul_eq_mul, hww, hwz z, hwv0]; ring,
          neg_smul, sub_neg_eq_add]; module
      right_inv w := Subtype.ext <| by
        change w₀ + _ - Q _ • v = w.1
        rw [show Q (w.1 - w₀ - Q.polarBilin w₀ w.1 • v) = -Q.polarBilin w₀ w.1 by
          rw [quad_sub_smul_of_eq_zero Q hQv, Q.polarBilin.map_sub, LinearMap.sub_apply,
            (QuadraticMap.isSymm_polarBilin Q).eq w.1 v, w.2.2, hwv0, sub_self, mul_zero,
            sub_zero, sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg, w.2.1, hw0, zero_add,
            zero_add, QuadraticMap.polar_neg_right, ← QuadraticMap.polarBilin_apply_apply,
            (QuadraticMap.isSymm_polarBilin Q).eq w.1 w₀], neg_smul, sub_neg_eq_add]; module }
  rw [← Nat.card_congr eqv, Nat.card_congr (Module.finBasis K W).equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, BilinForm.finrank_orthogonal hQ H, show Module.finrank K H = 2 from by
      rw [← (hypSpanEquiv hQv hw0 hvw0).toLinearEquiv.finrank_eq]; simp]

/-- In dimension `0`, `|Aschbacher.orthogonalSubgroup Q| = 1`. -/
theorem natCard_orthogonalSubgroup_finrank_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hdim : Module.finrank K V = 0) : Nat.card (Aschbacher.orthogonalSubgroup Q) = 1 := by
  have := Module.finrank_zero_iff.mp hdim; let _ : Unique (Aschbacher.orthogonalSubgroup Q) :=
    ⟨⟨1⟩, fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)⟩
  exact Nat.card_unique

/-- In dimension `1` with polar-nondegenerate `Q`, `|Aschbacher.orthogonalSubgroup Q| = 2`. -/
theorem natCard_orthogonalSubgroup_finrank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hdim : Module.finrank K V = 1) :
    Nat.card (Aschbacher.orthogonalSubgroup Q) = 2 := by
  let _ : NeZero (2 : K) := ⟨two_ne_zero_of_odd_polar' hQ (hdim ▸ odd_one)⟩
  have := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.one_pos)
  have hQ0 : Q ≠ 0 := fun h0 ↦ let ⟨v, hv⟩ := exists_ne (0 : V); hv (hQ.1 v fun _ ↦ by
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h0])
  rw [Nat.card_congr (orthogonalSubgroupEquivTauCeti Q).toEquiv,
    card_orthogonalGroup_of_finrank_eq_one hQ0 hdim]

private lemma cardO_congr {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (e : Q₁.IsometryEquiv Q₂) :
    Nat.card (orthogonalSubgroup Q₁) = Nat.card (orthogonalSubgroup Q₂) := Nat.card_congr
  ((orthogonalSubgroupEquivTauCeti Q₁).toEquiv.trans
    (e.orthogonalGroupCongr.toEquiv.trans (orthogonalSubgroupEquivTauCeti Q₂).symm.toEquiv))

private def fin2Equiv {K : Type*} [Field K] (a b c d a' b' c' d' : K)
    (hl : ∀ x : Fin 2 → K, a' * (a * x 0 + b * x 1) + b' * (c * x 0 + d * x 1) = x 0 ∧
      c' * (a * x 0 + b * x 1) + d' * (c * x 0 + d * x 1) = x 1)
    (hr : ∀ x : Fin 2 → K, a * (a' * x 0 + b' * x 1) + b * (c' * x 0 + d' * x 1) = x 0 ∧
      c * (a' * x 0 + b' * x 1) + d * (c' * x 0 + d' * x 1) = x 1) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  ⟨⟨⟨fun x ↦ ![a * x 0 + b * x 1, c * x 0 + d * x 1], fun _ _ ↦ by ext i; fin_cases i <;>
    simp <;> ring⟩, fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
    fun x ↦ ![a' * x 0 + b' * x 1, c' * x 0 + d' * x 1],
    fun x ↦ by ext i; fin_cases i <;> [exact (hl x).1; exact (hl x).2],
    fun x ↦ by ext i; fin_cases i <;> [exact (hr x).1; exact (hr x).2]⟩

private noncomputable def hypGroupEquiv (K : Type*) [Field K] :
    Bool × Kˣ ≃ orthogonalGroup (hyperbolicPlane K) := by
  classical
  let H := hyperbolicPlane K
  let diag (a : Kˣ) : orthogonalGroup H := ⟨fin2Equiv a 0 0 a⁻¹ a⁻¹ 0 0 a (fun _ ↦ by simp)
    (fun _ ↦ by simp), mem_orthogonalGroup_iff.mpr fun _ ↦ by
      simp [H, hyperbolicPlane_apply, fin2Equiv]; field_simp⟩
  let swap : orthogonalGroup H := ⟨fin2Equiv 0 1 1 0 0 1 1 0 (fun _ ↦ by simp) (fun _ ↦ by simp),
    mem_orthogonalGroup_iff.mpr fun _ ↦ by simp [H, hyperbolicPlane_apply, fin2Equiv, mul_comm]⟩
  have hne (g : orthogonalGroup H) (hg : g.1 ![1, 0] 1 = 0) : g.1 ![1, 0] 0 ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun (g.1.injective (show g.1 ![1, 0] = g.1 0 by
      rw [map_zero]; ext i; fin_cases i <;> simp [h0, hg])) 0)
  refine ⟨fun (b, a) ↦ if b then swap * diag a else diag a, fun g ↦ if h : g.1 ![1, 0] 1 = 0
      then (false, Units.mk0 _ (hne g h)) else (true, Units.mk0 _ h),
    fun (b, a) ↦ by cases b <;> simp [swap, diag, fin2Equiv, a.ne_zero], fun g ↦ ?_⟩
  let v := g.1 ![1, 0]; let w := g.1 ![0, 1]
  have hQ0 (u : Fin 2 → K) (hu : H u = 0) : g.1 u 0 * g.1 u 1 = 0 := by
    simpa [H, hyperbolicPlane_apply, hu] using map_app_of_mem_orthogonalGroup g.2 u
  have hpol : v 0 * w 1 + v 1 * w 0 = 1 := by
    have hp := polarBilin_apply_of_mem_orthogonalSubgroup
      ((mem_orthogonalSubgroup_iff_mem_tauCeti H).mpr g.2) ![1, 0] ![0, 1]
    rw [show H = hyperbolicPlane K from rfl, polarBilin_hyperbolicPlane_apply,
      polarBilin_hyperbolicPlane_apply] at hp; simpa [v, w] using hp
  have hbasis (x : Fin 2 → K) : g.1 x = x 0 • v + x 1 • w := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext i; fin_cases i <;> simp
  have hwH := hQ0 ![0, 1] (by simp [H, hyperbolicPlane_apply]); by_cases h1 : v 1 = 0
  · have hw1 : w 1 = (v 0)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [h1] using hpol)
    have hw0 : w 0 = 0 := (mul_eq_zero.mp hwH).resolve_right
      (by change w 1 ≠ 0; rw [hw1]; exact inv_ne_zero (hne g h1))
    simp only [show g.1 ![1, 0] 1 = 0 from h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    ext x i; rw [hbasis x]; fin_cases i <;> simp [diag, fin2Equiv, v, h1, hw0, hw1, mul_comm]
  · have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp (hQ0 ![1, 0] (by simp [H, hyperbolicPlane_apply]))).resolve_right h1
    have hw0 : w 0 = (v 1)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [hv0] using hpol)
    have hw1 : w 1 = 0 :=
      (mul_eq_zero.mp hwH).resolve_left (by change w 0 ≠ 0; rw [hw0]; exact inv_ne_zero h1)
    simp only [show g.1 ![1, 0] 1 ≠ 0 from h1, ↓reduceDIte, ↓reduceIte]; ext x i; rw [hbasis x]
    fin_cases i <;> simp [swap, diag, fin2Equiv, v, hv0, hw0, hw1, mul_comm]

private lemma cardMulAct {G S : Type*} [Group G] (H : Subgroup G) (s₀ : S) (act : G → S → S)
    (hrel : ∀ g₁ g₂, g₁⁻¹ * g₂ ∈ H ↔ act g₁ s₀ = act g₂ s₀) (htrans : ∀ s, ∃ g, act g s₀ = s) :
    Nat.card S * Nat.card H = Nat.card G := by
  let q : G ⧸ H → S :=
    Quotient.lift (fun g ↦ act g s₀) fun _ _ h ↦ (hrel _ _).mp (QuotientGroup.leftRel_apply.mp h)
  rw [← Nat.card_congr (Equiv.ofBijective q ⟨fun x y ↦ Quotient.inductionOn₂ x y fun _ _ h ↦
      QuotientGroup.eq.mpr ((hrel _ _).mpr h), fun s ↦ let ⟨g, hg⟩ := htrans s
      ⟨QuotientGroup.mk g, hg⟩⟩), ← Subgroup.card_eq_card_quotient_mul_card_subgroup H]

private lemma cardO_elliptic (K : Type*) [Field K] [Finite K] :
    Nat.card (orthogonalGroup (ellipticPlane K (anisotropicCoeff K))) = 2 * (Nat.card K + 1) := by
  classical
  let c := anisotropicCoeff K; let E := ellipticPlane K c
  let ref : orthogonalGroup E := ⟨fin2Equiv 1 1 0 (-1) 1 1 0 (-1) (fun _ ↦ ⟨by ring, by ring⟩)
    (fun _ ↦ ⟨by ring, by ring⟩), mem_orthogonalGroup_iff.mpr fun _ ↦ by
      simp [E, ellipticPlane_apply, fin2Equiv]; ring⟩
  have h4c : 4 * c - 1 ≠ 0 := fun h0 ↦ if h2 : (2 : K) = 0 then
    by simp [show (4 : K) = 2 * 2 from by norm_num, h2] at h0 else anisotropicCoeff_spec K 2⁻¹
    (by rw [show (4 : K) = 2 ^ 2 from by norm_num] at h0; field_simp [h2]; linear_combination h0)
  let stab : Subgroup (orthogonalGroup E) :=
    { carrier := {g | g.1 ![1, 0] = ![1, 0]}, one_mem' := rfl
      mul_mem' h1 h2 := (congrArg _ h2).trans h1
      inv_mem' hg := (LinearEquiv.symm_apply_eq _).mpr hg.symm }
  have hOS := cardMulAct stab (⟨![1, 0], by simp [E, ellipticPlane_apply]⟩ :
      {v : Fin 2 → K // E v = 1}) (fun g v ↦ ⟨g.1 v.1, (map_app_of_mem_orthogonalGroup g.2
        v.1).trans v.2⟩) (fun g₁ g₂ ↦ ⟨fun h ↦ Subtype.ext ((congrArg g₁.1 h).symm.trans
        (g₁.1.apply_symm_apply _)), fun h ↦ g₁.1.symm_apply_eq.mpr
        (congrArg Subtype.val h).symm⟩) fun v ↦ by
    obtain ⟨f, hf⟩ := exists_isometryEquiv_apply_eq_of_map_eq_of_finite
      (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)
      (by simp [E, ellipticPlane_apply, v.2] : E ![1, 0] = E v.1) (by simp [ellipticPlane_apply])
    exact ⟨(orthogonalGroupEquivIsometryEquiv E).symm f, Subtype.ext
      ((congrFun (coe_orthogonalGroupEquivIsometryEquiv_symm E f) ![1, 0]).trans hf)⟩
  let f (b : Bool) : stab := if b then ⟨ref, by ext i; fin_cases i <;> simp [ref, fin2Equiv]⟩
    else 1
  have hf_bij : Function.Bijective f := ⟨fun b₁ b₂ h ↦ by
      have h0 := congrArg (fun g : stab ↦ g.1.1 ![0, 1] 0) h
      cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h0 (by simp [f, ref, fin2Equiv]),
    fun g ↦ by
      let a := g.1.1 ![0, 1] 0; let b := g.1.1 ![0, 1] 1
      have h2ab : 2 * a + b = 1 := by
        have hp := polarBilin_apply_of_mem_orthogonalSubgroup
          ((mem_orthogonalSubgroup_iff_mem_tauCeti E).mpr g.1.2) ![1, 0] ![0, 1]
        rw [g.2, show g.1.1 ![0, 1] = ![a, b] by ext i; fin_cases i <;> rfl] at hp
        simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, E, ellipticPlane_apply]
          at hp; linear_combination hp
      have hEc : a ^ 2 + a * b + c * b ^ 2 = c := by
        simpa [E, ellipticPlane_apply, a, b] using map_app_of_mem_orthogonalGroup g.1.2 ![0, 1]
      have ha : a = 0 ∨ a = 1 := (mul_eq_zero.mp (mul_eq_zero.mp (by
        rw [eq_sub_of_add_eq' h2ab] at hEc; linear_combination hEc :
          (4 * c - 1) * (a * (a - 1)) = 0) |>.resolve_left h4c)).imp id sub_eq_zero.mp
      have hbasis (x : Fin 2 → K) : g.1.1 x = x 0 • ![1, 0] + x 1 • g.1.1 ![0, 1] := by
        rw [← g.2, ← map_smul, ← map_smul, ← map_add]; congr 1; ext i; fin_cases i <;> simp
      have hfin (bl : Bool) (ha' : a = if bl then 1 else 0) (hb' : b = if bl then -1 else 1) :
          ∃ bl' : Bool, f bl' = g := ⟨bl, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ by
        rw [hbasis x]; ext i
        cases bl <;> fin_cases i <;> simp [f, ref, fin2Equiv, a, b, ha', hb']))⟩
      exact ha.elim (fun h ↦ hfin false (by simp [h]) (by simp; linear_combination h2ab - 2 * h))
        (fun h ↦ hfin true (by simp [h]) (by simp; linear_combination h2ab - 2 * h))⟩
  rw [← hOS, ← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, natCard_preimage_ellipticPlane_anisotropicCoeff_ne_zero K one_ne_zero,
    mul_comm]

/-- In dimension `2` over a finite field `K` with polar-nondegenerate `Q`,
`|Aschbacher.orthogonalSubgroup Q| = 2 * (|K| - Q.orthogonalSign.intVal)`. -/
theorem natCard_orthogonalSubgroup_finrank_two {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hdim : Module.finrank K V = 2) :
    Nat.card (Aschbacher.orthogonalSubgroup Q) =
      2 * ((Nat.card K : ℤ) - Q.orthogonalSign.intVal).toNat := by
  have hev : Even (Module.finrank K V) := ⟨1, by omega⟩
  have hne0 : Q.orthogonalSign ≠ .zero := mt orthogonalSign_eq_zero_iff.mp (by rw [hdim]; decide)
  have := Finite.one_lt_card (α := K); cases hsig : Q.orthogonalSign
  · exact absurd hsig hne0
  · obtain ⟨e⟩ := (equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite hev ⟨1, by
      simp⟩ hQ (polarBilin_hyperbolicPlane_nondegenerate K)).mpr ⟨by simp [hdim],
        hsig.trans signHypPlane.symm⟩
    rw [cardO_congr e, Nat.card_congr (orthogonalSubgroupEquivTauCeti _).toEquiv,
      ← Nat.card_congr (hypGroupEquiv K), Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_bool, Nat.card_units, OrthogonalSign.intVal_plus]; omega
  · obtain ⟨e⟩ := (equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite hev ⟨1, by
      simp⟩ hQ (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)).mpr ⟨by simp [hdim],
        hsig.trans (orthogonalSign_ellipticPlane_anisotropicCoeff K).symm⟩
    rw [cardO_congr e, Nat.card_congr (orthogonalSubgroupEquivTauCeti _).toEquiv,
      cardO_elliptic K, OrthogonalSign.intVal_minus]; omega

private lemma choose2Add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with | zero => simp | succ b ih => rw [← Nat.add_assoc,
    Nat.choose_succ_succ _ 1, Nat.choose_succ_succ b 1]; simp [ih]; ring

private lemma oneAddSignPos {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) : 0 < 1 +
    (Q.orthogonalSign.intVal : ℝ) * (Nat.card K : ℝ)⁻¹ ^ (Module.finrank K V / 2) := by
  have hq1 : (1 : ℝ) < Nat.card K := by exact_mod_cast Finite.one_lt_card (α := K)
  rcases hd : Module.finrank K V with _ | _ | n
  · rw [signFinrank0 Q hd]; norm_num
  · rw [orthogonalSign_of_odd (hd ▸ odd_one)]; norm_num
  · have := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq1) (by omega : (n + 2) / 2 ≠ 0)
    have : (-1 : ℝ) ≤ Q.orthogonalSign.intVal := by
      exact_mod_cast (by cases Q.orthogonalSign <;> simp : -1 ≤ Q.orthogonalSign.intVal)
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (Nat.card K : ℝ)⁻¹) ((n + 2) / 2)]

private lemma signSqOne {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (hev : Even (Module.finrank K V)) :
    (Q.orthogonalSign.intVal : ℝ) ^ 2 = 1 := by
  have := mt (orthogonalSign_eq_zero_iff (Q := Q)).mp (Nat.not_odd_iff_even.mpr hev)
  exact_mod_cast (by cases h : Q.orthogonalSign <;> simp [h] at this ⊢ : _ = (1 : ℤ))

private lemma omegaEvenAlg {q σ : ℝ} (hq : q ≠ 0) (hσ : σ ^ 2 = 1) (m k : ℕ) (W : ℝ)
    (hd1 : 1 + σ * q⁻¹ ^ (m + 1) ≠ 0) (hd2 : 1 + σ * q⁻¹ ^ m ≠ 0) :
    (q ^ (2 * m + 1) + σ * (q - 1) * q ^ m - 1) * q ^ (2 * m) *
        (2 * q ^ k * W / (1 + σ * q⁻¹ ^ m)) = 2 * q ^ (k + (4 * m + 1)) *
      (W * (1 - (q ^ 2)⁻¹ ^ (m + 1))) / (1 + σ * q⁻¹ ^ (m + 1)) := by
  set A : ℝ := q ^ m; have hA : A ≠ 0 := pow_ne_zero m hq
  have hq0m : q⁻¹ ^ m = A⁻¹ := inv_pow q m; have hq1 : q⁻¹ ^ (m + 1) = (q * A)⁻¹ := by
    rw [inv_pow, ← pow_succ']
  rw [hq0m] at hd2; rw [hq1] at hd1
  have hAs : A + σ ≠ 0 := fun h0 ↦ hd2 (by field_simp [hA]; linear_combination h0)
  have hqAs : q * A + σ ≠ 0 := fun h0 ↦ hd1 (by field_simp [hq, hA]; linear_combination h0)
  rw [pow_succ', show q ^ (2 * m) = A ^ 2 by dsimp [A]; rw [mul_comm, pow_mul],
    show q ^ (k + (4 * m + 1)) = q ^ k * (q * A ^ 4) by
      dsimp [A]; rw [pow_add, pow_succ', show 4 * m = m * 4 by ring, pow_mul],
    show (q ^ 2)⁻¹ ^ (m + 1) = ((q * A) ^ 2)⁻¹ by
      dsimp [A]; rw [inv_pow, ← pow_mul, mul_comm 2, pow_mul, ← pow_succ'], hq1, hq0m]
  field_simp [hq, hA, hAs, hqAs]; ring_nf; rw [hσ]; ring

private lemma omegaOddAlg {q : ℝ} (hq : q ≠ 0) (m k : ℕ) (W : ℝ) :
    (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) * (2 * q ^ k * W) =
      2 * q ^ (k + (4 * m + 3)) * (W * (1 - (q ^ 2)⁻¹ ^ (m + 1))) := by
  set A : ℝ := q ^ m; have hA : A ≠ 0 := pow_ne_zero m hq
  have h1 : q ^ (2 * m + 2) = q ^ 2 * A ^ 2 := by dsimp [A]; rw [pow_add, pow_mul]; ring
  rw [h1, show q ^ (2 * m + 1) = q * A ^ 2 by dsimp [A]; rw [pow_succ, pow_mul]; ring,
    show q ^ (k + (4 * m + 3)) = q ^ k * (q ^ 3 * A ^ 4) by
      dsimp [A]; rw [pow_add, pow_add, show 4 * m = m * 4 by ring, pow_mul]; ring,
    show (q ^ 2)⁻¹ ^ (m + 1) = (q ^ 2 * A ^ 2)⁻¹ by
      rw [inv_pow, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega, h1]]; field_simp [hq, hA]

private lemma cardO_step {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {v₀ w₀ : V}
    (hv₀ : v₀ ≠ 0) (hQv₀ : Q v₀ = 0) (hw₀ : Q w₀ = 0) (hvw₀ : Q.polarBilin v₀ w₀ = 1) :
    Nat.card (orthogonalSubgroup Q) = (Nat.card {v : V // Q v = 0} - 1) *
      Nat.card K ^ (Module.finrank K V - 2) * Nat.card (orthogonalSubgroup (Q.restrict
        (BilinForm.orthogonal Q.polarBilin (Submodule.span K ({v₀, w₀} : Set V))))) := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let S := {p : V × V // p.1 ≠ 0 ∧ Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1}
  let act (g : orthogonalSubgroup Q) (p : S) : S := ⟨((g : V ≃ₗ[K] V) p.1.1,
    (g : V ≃ₗ[K] V) p.1.2), fun h ↦ p.2.1 ((g : V ≃ₗ[K] V).injective (by simpa using h)),
    ((mem_orthogonalSubgroup_iff Q).mp g.2 _).trans p.2.2.1,
    ((mem_orthogonalSubgroup_iff Q).mp g.2 _).trans p.2.2.2.1,
    (polarBilin_apply_of_mem_orthogonalSubgroup g.2 _ _).trans p.2.2.2.2⟩
  have htrans (p₁ p₂ : S) : ∃ g : orthogonalSubgroup Q, act g p₁ = p₂ := by
    let e₁ := hypSpanEquiv p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2
    let e₂ := hypSpanEquiv p₂.2.2.1 p₂.2.2.2.1 p₂.2.2.2.2
    obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_extension_of_finite hQ
      (polarBilin_nondegenerate_of_equiv (polarBilin_hyperbolicPlane_nondegenerate K) e₁)
      (e₁.symm.trans e₂)
    let g := (orthogonalSubgroupEquivTauCeti Q).symm
      ((orthogonalGroupEquivIsometryEquiv Q).symm Φ)
    have hpt (z : Fin 2 → K) : (g : V ≃ₗ[K] V) (z 0 • p₁.1.1 + z 1 • p₁.1.2) =
        z 0 • p₂.1.1 + z 1 • p₂.1.2 := by
      have hgcoe : (g : V ≃ₗ[K] V) =
          (((orthogonalGroupEquivIsometryEquiv Q).symm Φ : orthogonalGroup Q) : V ≃ₗ[K] V) :=
        coe_orthogonalSubgroupEquivTauCeti_symm Q _
      rw [hgcoe]
      exact (congrFun (coe_orthogonalGroupEquivIsometryEquiv_symm Q Φ) _).trans
        ((hΦ (e₁ z)).trans (congrArg (fun u ↦ (e₂ u : V)) (e₁.symm_apply_apply z)))
    exact ⟨g, Subtype.ext (Prod.ext (by simpa using hpt ![1, 0]) (by simpa using hpt ![0, 1]))⟩
  have hS_card : Nat.card S =
      (Nat.card {v : V // Q v = 0} - 1) * Nat.card K ^ (Module.finrank K V - 2) := by
    let _ := Fintype.ofFinite {v : V // Q v = 0}
    let _ := Fintype.ofFinite {v : V // v ≠ 0 ∧ Q v = 0}
    have hV0 := (Fintype.card_congr (⟨fun v ↦ if h : v.1 = 0 then none else some ⟨v.1, h, v.2⟩,
      fun x ↦ x.elim ⟨0, map_zero Q⟩ fun v ↦ ⟨v.1, v.2.2⟩, fun v ↦ by
        dsimp; split_ifs with h <;> [exact Subtype.ext h.symm; rfl],
      fun | none => by simp | some v => by simp [v.2.1]⟩ :
      {v : V // Q v = 0} ≃ Option {v : V // v ≠ 0 ∧ Q v = 0})).trans Fintype.card_option
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hV0
    rw [Nat.card_congr (⟨fun p ↦ ⟨⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2⟩⟩,
        fun ⟨v, w⟩ ↦ ⟨(v.1, w.1), v.2.1, v.2.2, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : S ≃
        Σ v : {v : V // v ≠ 0 ∧ Q v = 0}, {w : V // Q w = 0 ∧ Q.polarBilin v.1 w = 1}),
      Nat.card_sigma, Finset.sum_congr rfl (fun v _ ↦ natCard_hyperbolicPartner_eq hQ v.2.1
        v.2.2), Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      hV0, Nat.add_sub_cancel]
  let H₀ := Submodule.span K ({v₀, w₀} : Set V)
  let stab₀ : Subgroup (orthogonalSubgroup Q) :=
    { carrier := {g | (g : V ≃ₗ[K] V) v₀ = v₀ ∧ (g : V ≃ₗ[K] V) w₀ = w₀}, one_mem' := ⟨rfl, rfl⟩
      mul_mem' h₁ h₂ := ⟨(congrArg _ h₂.1).trans h₁.1, (congrArg _ h₂.2).trans h₁.2⟩
      inv_mem' {g} hg := ⟨(g : V ≃ₗ[K] V).symm_apply_eq.mpr hg.1.symm,
        (g : V ≃ₗ[K] V).symm_apply_eq.mpr hg.2.symm⟩ }
  have hrel (g₁ g₂ : orthogonalSubgroup Q) {x : V} : ((g₁⁻¹ * g₂ : orthogonalSubgroup Q) :
      V ≃ₗ[K] V) x = x ↔ (g₁ : V ≃ₗ[K] V) x = (g₂ : V ≃ₗ[K] V) x :=
    (g₁ : V ≃ₗ[K] V).symm_apply_eq.trans eq_comm
  have hOS := cardMulAct stab₀ ⟨(v₀, w₀), hv₀, hQv₀, hw₀, hvw₀⟩ act (fun g₁ g₂ ↦
    ⟨fun h ↦ Subtype.ext (Prod.ext ((hrel g₁ g₂).mp h.1) ((hrel g₁ g₂).mp h.2)), fun h ↦
      ⟨(hrel g₁ g₂).mpr (congrArg (fun p : S ↦ p.1.1) h),
        (hrel g₁ g₂).mpr (congrArg (fun p : S ↦ p.1.2) h)⟩⟩) (htrans _)
  have hH₀_nd := polarBilin_nondegenerate_of_equiv
    (polarBilin_hyperbolicPlane_nondegenerate K) (hypSpanEquiv hQv₀ hw₀ hvw₀)
  have hfix (g : stab₀) {x : V} (hx : x ∈ H₀) :
      ((g.1 : orthogonalSubgroup Q) : V ≃ₗ[K] V) x = x := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx; simp [g.2.1, g.2.2]
  let e := orthogonalStabilizerMulEquiv Q hH₀_nd
  have hm (g : stab₀) : g.1 ∈ orthogonalSubspaceStabilizer Q H₀ :=
    mem_orthogonalSubspaceStabilizer_iff.mpr (le_antisymm
      (fun _ ⟨x, hx, h⟩ ↦ h ▸ (hfix g hx).symm ▸ hx) fun x hx ↦ ⟨x, hx, hfix g hx⟩)
  let eStab : stab₀ ≃ orthogonalSubgroup (Q.restrict (BilinForm.orthogonal Q.polarBilin H₀)) :=
    { toFun g := (e ⟨g.1, hm g⟩).2
      invFun k := let g₀ := e.symm (1, k)
        have hg₀ {u : V} (hu : u ∈ H₀) : ((g₀.1 : orthogonalSubgroup Q) : V ≃ₗ[K] V) u = u := by
          rw [← coe_orthogonalStabilizerRestrictHom_apply Q H₀ g₀ ⟨u, hu⟩,
            ← orthogonalStabilizerMulEquiv_apply_fst Q hH₀_nd g₀]; simp [g₀, e]
        ⟨g₀.1, hg₀ (Submodule.subset_span (Set.mem_insert v₀ {w₀})),
          hg₀ (Submodule.subset_span (Set.mem_insert_of_mem v₀ rfl))⟩
      left_inv g := Subtype.ext <| by
        have h1 : (1, (e ⟨g.1, hm g⟩).2) = e ⟨g.1, hm g⟩ := Prod.ext (by
          rw [orthogonalStabilizerMulEquiv_apply_fst Q hH₀_nd]
          exact Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext
            ((coe_orthogonalStabilizerRestrictHom_apply Q H₀ ⟨g.1, hm g⟩ x).trans
              (hfix g x.2)).symm)) rfl
        dsimp only; exact congrArg Subtype.val
          ((congrArg e.symm h1).trans (e.symm_apply_apply ⟨g.1, hm g⟩))
      right_inv k := congrArg Prod.snd (e.apply_symm_apply (1, k)) }
  rw [← hOS, hS_card, Nat.card_congr eStab]

private lemma cardO_aux {K : Type*} [Field K] [Finite K] (d : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V},
      Q.polarBilin.Nondegenerate → Module.finrank K V = d →
      (Nat.card (orthogonalSubgroup Q) : ℝ) =
        2 * (Nat.card K : ℝ) ^ (Module.finrank K V).choose 2 *
          omegaProd (Module.finrank K V / 2) ((Nat.card K : ℝ) ^ 2) / (1 +
            (Q.orthogonalSign.intVal : ℝ) * (Nat.card K : ℝ)⁻¹ ^ (Module.finrank K V / 2)) := by
  induction d using Nat.strong_induction_on with | ind d ih =>
  intro V _ _ _ Q hQ hdim
  have hq0 : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  rcases d with _ | _ | _ | d'
  · rw [natCard_orthogonalSubgroup_finrank_zero hdim, signFinrank0 Q hdim, hdim]
    norm_num [omegaProd_zero]
  · rw [natCard_orthogonalSubgroup_finrank_one hQ hdim, hdim,
      orthogonalSign_of_odd (hdim ▸ odd_one)]; norm_num [omegaProd_zero]
  · have hσ2 := signSqOne Q ⟨1, by omega⟩; have := Finite.one_lt_card (α := K)
    have htoNat : (((Nat.card K : ℤ) - Q.orthogonalSign.intVal).toNat : ℝ) =
        (Nat.card K : ℝ) - Q.orthogonalSign.intVal := by
      exact_mod_cast Int.toNat_of_nonneg (by cases Q.orthogonalSign <;> simp <;> omega)
    have hden := (oneAddSignPos Q).ne'; rw [hdim, show (2 : ℕ) / 2 = 1 from rfl, pow_one] at hden
    rw [natCard_orthogonalSubgroup_finrank_two hQ hdim, Nat.cast_mul, htoNat, hdim]
    simp only [Nat.choose_self, show (2 : ℕ) / 2 = 1 from rfl, pow_one, omegaProd_one,
      Nat.cast_ofNat]; rw [eq_div_iff hden]; field_simp [hq0]; ring_nf; rw [hσ2]; ring
  · obtain ⟨v₀, w₀, hv₀, hQv₀, hw₀, hvw₀⟩ := exists_hyperbolicPair hQ (Or.inl (by omega))
    let H₀ := Submodule.span K ({v₀, w₀} : Set V)
    let W₀ := BilinForm.orthogonal Q.polarBilin H₀; let e₀ := hypSpanEquiv hQv₀ hw₀ hvw₀
    have hH₀_nd := polarBilin_nondegenerate_of_equiv
      (polarBilin_hyperbolicPlane_nondegenerate K) e₀
    have hH₀_dim : Module.finrank K H₀ = 2 := by rw [← e₀.toLinearEquiv.finrank_eq]; simp
    have hW₀_dim : Module.finrank K W₀ = d' + 1 := by
      rw [BilinForm.finrank_orthogonal hQ H₀, hH₀_dim, hdim]; omega
    have hW₀_sign : orthogonalSign (Q.restrict W₀) = Q.orthogonalSign := by
      have hm := orthogonalSign_eq_mul_restrict_orthogonal hQ H₀ hH₀_nd (Or.inl ⟨1, by omega⟩)
      rwa [(orthogonalSign_congr e₀).symm.trans signHypPlane, OrthogonalSign.plus_mul,
        eq_comm] at hm
    have hcard_R : (Nat.card (orthogonalSubgroup Q) : ℝ) =
        ((Nat.card {v : V // Q v = 0} : ℝ) - 1) * (Nat.card K : ℝ) ^ (d' + 1) *
          (Nat.card (orthogonalSubgroup (Q.restrict W₀)) : ℝ) := by
      let _ : Finite V := Module.finite_of_finite K
      have h := congrArg (Nat.cast (R := ℝ)) (cardO_step hQ hv₀ hQv₀ hw₀ hvw₀)
      rwa [hdim, show d' + 3 - 2 = d' + 1 by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub
        (@Nat.card_pos _ ⟨⟨0, map_zero Q⟩⟩ inferInstance), Nat.cast_pow, Nat.cast_one] at h
    have hih := ih (d' + 1) (by omega)
      (nondegenerate_polarBilin_restrict_orthogonal hQ H₀ hH₀_nd) hW₀_dim
    rw [hW₀_sign] at hih; have hch' : (Module.finrank K V).choose 2 =
        (Module.finrank K W₀).choose 2 + (2 * (d' + 1) + 1) := by
      rw [hdim, hW₀_dim, show d' + 3 = (d' + 1) + 2 by omega, choose2Add]
      norm_num [Nat.choose_self]; omega
    set q : ℝ := (Nat.card K : ℝ); set m : ℕ := (d' + 3) / 2 - 1
    have hdivV : Module.finrank K V / 2 = m + 1 := by omega
    have hdivW : Module.finrank K W₀ / 2 = m := by omega
    rcases (by omega : d' + 3 = 2 * (m + 1) ∨ d' + 3 = 2 * (m + 1) + 1) with hm | hm
    · have hcnt_R : (Nat.card {v : V // Q v = 0} : ℝ) =
          q ^ (2 * m + 1) + (Q.orthogonalSign.intVal : ℝ) * (q - 1) * q ^ m := by
        have hc := natCard_preimage_zero_even_int hQ (by omega : 1 ≤ m + 1) (by omega)
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel] at hc
        dsimp only [q]; exact_mod_cast hc
      have hσ2 := signSqOne Q (by rw [hdim, hm]; exact ⟨m + 1, by omega⟩)
      have hdenV := (oneAddSignPos Q).ne'; rw [hdivV] at hdenV
      have hdenW := (oneAddSignPos (Q.restrict W₀)).ne'; rw [hW₀_sign, hdivW] at hdenW
      rw [hcard_R, hcnt_R, hih, hdivV, hdivW, omegaProd_succ, hch',
        show d' + 1 = 2 * m by omega, show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
      exact omegaEvenAlg hq0 hσ2 m _ _ hdenV hdenW
    · let _ : Invertible (2 : K) :=
        invertibleOfNonzero (two_ne_zero_of_odd_polar' hQ ⟨m + 1, by omega⟩)
      have hcnt_R : (Nat.card {v : V // Q v = 0} : ℝ) = q ^ (2 * m + 2) := by
        have hc := natCard_preimage_zero_odd hQ (by omega : Module.finrank K V = 2 * (m + 1) + 1)
        rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hc; dsimp only [q]; exact_mod_cast hc
      rw [hcard_R, hcnt_R, hih, hdivV, hdivW, omegaProd_succ,
        orthogonalSign_of_odd ⟨m + 1, by omega⟩, hch', show d' + 1 = 2 * m + 1 by omega,
        show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
      simp only [OrthogonalSign.intVal_zero, Int.cast_zero, zero_mul, add_zero, div_one]
      exact omegaOddAlg hq0 m _ _

/-- **Order of the finite orthogonal group** (`[E:SpOord]`): for any finite-dimensional
polar-nondegenerate quadratic space `(V, Q)` over a finite field `K`,
`|O(Q)| = 2 * q^{\binom{d}{2}} * ω_{\lfloor d/2 \rfloor}(q^2) / (1 + σ q^{-\lfloor d/2 \rfloor})`
where `d = dim V`, `q = |K|`, and `σ = Q.orthogonalSign.intVal`. -/
theorem natCard_orthogonalSubgroup_omegaProd {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    (Nat.card (Aschbacher.orthogonalSubgroup Q) : ℝ) =
      2 * (Nat.card K : ℝ) ^ (Module.finrank K V).choose 2 *
        QCalculus.omegaProd (Module.finrank K V / 2) ((Nat.card K : ℝ) ^ 2) /
        (1 + (Q.orthogonalSign.intVal : ℝ) *
          (Nat.card K : ℝ)⁻¹ ^ (Module.finrank K V / 2)) :=
  cardO_aux (Module.finrank K V) hQ rfl

private lemma exMemProd {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q : QuadraticForm K V} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (heqv : (Q₁.prod Q₂).Equivalent Q) {e : ℕ}
    (hdim₁ : Module.finrank K V₁ = e) {σ : OrthogonalSign} (hsig₁ : Q₁.orthogonalSign = σ) :
    ∃ U : Submodule K V, U ∈ orthogonalNondegenerateSubspaces Q e σ := by
  obtain ⟨Φ⟩ := heqv
  let e₁ : Q₁.IsometryEquiv (Q.restrict (LinearMap.range (Φ.toLinearMap.comp
      (LinearMap.inl K V₁ V₂)))) := ⟨LinearEquiv.ofInjective _ (Φ.toLinearEquiv.injective.comp
    LinearMap.inl_injective), fun x ↦ by change Q (Φ (x, 0)) = Q₁ x; simp⟩
  exact ⟨_, mem_orthogonalNondegenerateSubspaces_iff.mpr
    ⟨e₁.toLinearEquiv.finrank_eq.symm.trans hdim₁,
      polarBilin_nondegenerate_of_equiv hQ₁ e₁, (orthogonalSign_congr e₁).symm.trans hsig₁⟩⟩

private lemma polarNdProd {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (B := (Q₁.prod Q₂).polarBilin)
    (QuadraticMap.isSymm_polarBilin _).isRefl).mpr fun x hx ↦ Prod.ext
    (h₁.1 x.1 fun y ↦ by simpa [QuadraticMap.polar, QuadraticMap.prod_apply] using hx (y, 0))
    (h₂.1 x.2 fun y ↦ by simpa [QuadraticMap.polar, QuadraticMap.prod_apply] using hx (0, y))

/-- **Existence of nondegenerate `e`-subspaces of sign `σ`**: over a finite field `K`,
`orthogonalNondegenerateSubspaces Q e σ` is nonempty whenever `Even e`, `e ≤ dim V`, `σ ≠ .zero`,
`e = 0 → σ = .plus`, and `e = dim V → σ = Q.orthogonalSign`. -/
theorem exists_mem_orthogonalNondegenerateSubspaces {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e) (hle : e ≤ Module.finrank K V)
    {σ : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero) (h0 : e = 0 → σ = .plus)
    (hd : e = Module.finrank K V → σ = Q.orthogonalSign) :
    ∃ U : Submodule K V, U ∈ orthogonalNondegenerateSubspaces Q e σ := by
  rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he0
  · exact ⟨⊥, mem_orthogonalNondegenerateSubspaces_iff.mpr
      ⟨_root_.finrank_bot K V, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (B := (Q.restrict ⊥).polarBilin) (QuadraticMap.isSymm_polarBilin _).isRefl).mpr
        fun x _ ↦ Subsingleton.elim x 0, by rw [h0 rfl, signFinrank0 _ (_root_.finrank_bot K V)]⟩⟩
  rcases eq_or_lt_of_le hle with rfl | hed
  · let eT : (Q.restrict (⊤ : Submodule K V)).IsometryEquiv Q := ⟨Submodule.topEquiv, fun _ ↦ rfl⟩
    exact ⟨⊤, mem_orthogonalNondegenerateSubspaces_iff.mpr
      ⟨(Submodule.topEquiv (R := K) (M := V)).finrank_eq,
        polarBilin_nondegenerate_of_equiv hQ eT.symm,
        (orthogonalSign_congr eT).trans (hd rfl).symm⟩⟩
  obtain ⟨Q₁, hQ₁_nd, hQ₁_sig⟩ := exists_nondegenerate_orthogonalSign K he hσ
    fun _ ↦ by rcases he with ⟨a, rfl⟩; omega
  have hQ₁_dim : Module.finrank K (Fin e → K) = e := Module.finrank_fin_fun K
  rcases Nat.even_or_odd (Module.finrank K V) with heV | hoV
  · have hde : Even (Module.finrank K V - e) := by
      rcases he with ⟨a, rfl⟩; obtain ⟨b, hb⟩ := heV; exact ⟨b - a, by omega⟩
    have hσ₂ : σ.mul Q.orthogonalSign ≠ .zero := by
      have := mt (orthogonalSign_eq_zero_iff (Q := Q)).mp (Nat.not_odd_iff_even.mpr heV)
      cases σ <;> cases h : Q.orthogonalSign <;> simp_all
    obtain ⟨Q₂, hQ₂_nd, hQ₂_sig⟩ := exists_nondegenerate_orthogonalSign K hde hσ₂
      fun _ ↦ by rcases hde with ⟨a, ha⟩; omega
    refine exMemProd hQ₁_nd ((equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite
      (by rw [Module.finrank_prod, hQ₁_dim, Module.finrank_fin_fun]; exact he.add hde) heV
      (polarNdProd hQ₁_nd hQ₂_nd) hQ).mpr ⟨by
        rw [Module.finrank_prod, hQ₁_dim, Module.finrank_fin_fun]; omega, by
      rw [orthogonalSign_prod hQ₁_nd hQ₂_nd (Or.inl (hQ₁_dim.symm ▸ he)), hQ₁_sig, hQ₂_sig,
        ← OrthogonalSign.mul_assoc, OrthogonalSign.mul_self_eq_plus_of_ne_zero hσ,
        OrthogonalSign.plus_mul]⟩) hQ₁_dim hQ₁_sig
  · let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_odd_polar' hQ hoV)
    have hQ_r := nondegenerate_of_polarBilin_nondegenerate hQ
    have hQ₁_r := nondegenerate_of_polarBilin_nondegenerate hQ₁_nd
    let s := RegularFormClass.discr (formClass Q hQ_r) -
      RegularFormClass.discr (formClass Q₁ hQ₁_r)
    let w : Fin (Module.finrank K V - e) → Kˣ :=
      fun i ↦ if i.1 = 0 then Additive.toMul (Quotient.out s) else 1
    let Q₂ := QuadraticMap.weightedSumSquares K (fun i ↦ (w i : K))
    have hQ₂_r : Q₂.Nondegenerate :=
      QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ (w i).isUnit.isRegular
    refine exMemProd hQ₁_nd ((QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite
        (Q₁.prod Q₂) (hQ₁_r.prod hQ₂_r) Q hQ_r).mpr ⟨by
          rw [Module.finrank_prod, hQ₁_dim, Module.finrank_fin_fun]; omega, ?_⟩) hQ₁_dim hQ₁_sig
    have hw : ∏ i : Fin (Module.finrank K V - e), w i = Additive.toMul (Quotient.out s) := by
      rw [Finset.prod_eq_single ⟨0, Nat.sub_pos_of_lt hed⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr
        fun h ↦ absurd (Fin.ext h) hj) (fun h ↦ absurd (Finset.mem_univ _) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [formClass_prod Q₁ hQ₁_r Q₂ hQ₂_r, RegularFormClass.discr_add,
      discr_formClass_weightedSumSquares w hQ₂_r, hw, squareClass_toMul_out s]
    dsimp only [s]; abel

/-- Orbit-stabilizer identity for `orthogonalNondegenerateSubspaces Q e σ` (even `e`):
`|\mathcal{O}_{e,\sigma}(V)| \cdot |O(Q|_U)| \cdot |O(Q|_{U^\perp})| = |O(Q)|`. -/
theorem natCard_orthogonalNondegenerateSubspaces_mul_stabilizer {K V : Type*} [Field K]
    [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e)
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    Nat.card (orthogonalNondegenerateSubspaces Q e σ) *
        (Nat.card (Aschbacher.orthogonalSubgroup (Q.restrict U)) *
          Nat.card (Aschbacher.orthogonalSubgroup
            (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin U)))) =
      Nat.card (Aschbacher.orthogonalSubgroup Q) := by
  have hOrb := cardMulAct (orthogonalSubspaceStabilizer Q U)
    (⟨U, hU⟩ : orthogonalNondegenerateSubspaces Q e σ) (· • ·)
    (fun _ _ ↦ by rw [smul_eq_iff_eq_inv_smul, ← mul_smul, eq_comm, Subtype.ext_iff,
      smul_coe_orthogonalSubgroup, mem_orthogonalSubspaceStabilizer_iff])
    fun W ↦ let ⟨g, hg, hm⟩ := exists_orthogonalSubgroup_map_eq hQ he hU W.2
      ⟨⟨g, hg⟩, Subtype.ext hm⟩
  rw [← hOrb, Nat.card_congr
    (orthogonalStabilizerMulEquiv Q
      (restrict_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces hU)).toEquiv,
    Nat.card_prod]

/-- **Exact count of nondegenerate `e`-subspaces of sign `σ` (`[prop:pA(c)]`)**: for even `e ≤ d`
and `σ ∈ {.plus, .minus}` (`σ ≠ .zero`),
`|\mathcal{O}_{e,\sigma}(V)| = q^{e(d-e)} \frac{(1 + \sigma q^{-e/2})(1 + \epsilon \sigma
q^{-\lfloor d/2 \rfloor + e/2})}{2(1 + \epsilon q^{-\lfloor d/2 \rfloor})}
\frac{\omega_{\lfloor d/2 \rfloor}(q^2)}{\omega_{e/2}(q^2)
\omega_{\lfloor d/2 \rfloor - e/2}(q^2)}`. -/
theorem natCard_orthogonalNondegenerateSubspaces {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e) (hle : e ≤ Module.finrank K V)
    {σ : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero) :
    (Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) =
      (Nat.card K : ℝ) ^ (e * (Module.finrank K V - e)) *
        ((1 + (σ.intVal : ℝ) * (Nat.card K : ℝ)⁻¹ ^ (e / 2)) *
          (1 + (Q.orthogonalSign.intVal : ℝ) * (σ.intVal : ℝ) *
            (Nat.card K : ℝ)⁻¹ ^ (Module.finrank K V / 2 - e / 2)) /
          (2 * (1 + (Q.orthogonalSign.intVal : ℝ) *
            (Nat.card K : ℝ)⁻¹ ^ (Module.finrank K V / 2)))) *
        (QCalculus.omegaProd (Module.finrank K V / 2) ((Nat.card K : ℝ) ^ 2) /
          (QCalculus.omegaProd (e / 2) ((Nat.card K : ℝ) ^ 2) *
            QCalculus.omegaProd (Module.finrank K V / 2 - e / 2) ((Nat.card K : ℝ) ^ 2))) := by
  by_cases h0m : e = 0 ∧ σ = .minus
  · rcases h0m with ⟨rfl, rfl⟩
    have : IsEmpty (orthogonalNondegenerateSubspaces Q 0 .minus) := ⟨fun ⟨U, hU⟩ ↦
      absurd ((signFinrank0 (Q.restrict U)
        (finrank_of_mem_orthogonalNondegenerateSubspaces hU)).symm.trans
        (orthogonalSign_of_mem_orthogonalNondegenerateSubspaces hU)) (by decide)⟩; simp
  by_cases hdm : e = Module.finrank K V ∧ σ ≠ Q.orthogonalSign
  · rcases hdm with ⟨rfl, hne⟩
    have : IsEmpty (orthogonalNondegenerateSubspaces Q (Module.finrank K V) σ) :=
      ⟨fun ⟨U, hU⟩ ↦ hne ((orthogonalSign_of_mem_orthogonalNondegenerateSubspaces hU).symm.trans
        (orthogonalSign_congr ⟨LinearEquiv.ofTop U (Submodule.eq_top_of_finrank_eq
          (finrank_of_mem_orthogonalNondegenerateSubspaces hU)), fun _ ↦ rfl⟩))⟩
    have := mt (orthogonalSign_eq_zero_iff (Q := Q)).mp (Nat.not_odd_iff_even.mpr he)
    have hmul : (Q.orthogonalSign.intVal : ℝ) * (σ.intVal : ℝ) = -1 := by
      exact_mod_cast (by cases h : Q.orthogonalSign <;> cases σ <;> simp_all : _ = (-1 : ℤ))
    simp [Nat.card_of_isEmpty, hmul]
  obtain ⟨U, hU⟩ := exists_mem_orthogonalNondegenerateSubspaces hQ he hle hσ
    (fun _ ↦ by cases σ <;> simp_all) (fun hd ↦ by_contra fun hne ↦ hdm ⟨hd, hne⟩)
  have hU_dim := finrank_of_mem_orthogonalNondegenerateSubspaces hU
  have hU_nd := restrict_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces hU
  have hU_sig := orthogonalSign_of_mem_orthogonalNondegenerateSubspaces hU
  let W := BilinForm.orthogonal Q.polarBilin U
  have hW_dim := finrank_orthogonal_of_mem_orthogonalNondegenerateSubspaces Q hU
  have hW_sig := orthogonalSign_orthogonal_of_mem_orthogonalNondegenerateSubspaces hQ he hσ hU
  have hW_div : Module.finrank K W / 2 = Module.finrank K V / 2 - e / 2 := by
    rcases he with ⟨k, rfl⟩; rw [hW_dim]; omega
  let _ : Finite V := Module.finite_of_finite K
  have _ : Finite (U ≃ₗ[K] U) := Finite.of_injective _ DFunLike.coe_injective
  have _ : Finite (W ≃ₗ[K] W) := Finite.of_injective _ DFunLike.coe_injective
  have hmul : (Nat.card (orthogonalNondegenerateSubspaces Q e σ) : ℝ) *
      ((Nat.card (orthogonalSubgroup (Q.restrict U)) : ℝ) *
        (Nat.card (orthogonalSubgroup (Q.restrict W)) : ℝ)) =
      Nat.card (orthogonalSubgroup Q) := by
    dsimp only [W]
    exact_mod_cast natCard_orthogonalNondegenerateSubspaces_mul_stabilizer hQ he hU
  refine mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (hmul.trans ?_)
  have hq2 : (1 : ℝ) < (Nat.card K : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) < Nat.card K by exact_mod_cast Finite.one_lt_card (α := K)]
  have hdQ := (oneAddSignPos Q).ne'; have hdenU := (oneAddSignPos (Q.restrict U)).ne'
  have hdenW := (oneAddSignPos (Q.restrict W)).ne'
  rw [hU_dim, hU_sig] at hdenU; rw [hW_div, hW_sig, OrthogonalSign.intVal_mul, Int.cast_mul,
    mul_comm (σ.intVal : ℝ) (Q.orthogonalSign.intVal : ℝ)] at hdenW
  have hch : (Module.finrank K V).choose 2 = e * (Module.finrank K V - e) +
      (e.choose 2 + (Module.finrank K V - e).choose 2) := by
    have := choose2Add e (Module.finrank K V - e); rw [Nat.add_sub_of_le hle] at this; omega
  rw [natCard_orthogonalSubgroup_omegaProd hQ, natCard_orthogonalSubgroup_omegaProd hU_nd,
    natCard_orthogonalSubgroup_omegaProd
      (restrict_orthogonal_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces
        hQ hU),
    hU_dim, hU_sig, hW_div, hW_dim, hW_sig, OrthogonalSign.intVal_mul, Int.cast_mul,
    mul_comm (σ.intVal : ℝ) (Q.orthogonalSign.intVal : ℝ), hch, pow_add, pow_add]
  simp only [inv_eq_one_div] at hdQ hdenU hdenW ⊢
  field_simp [hdQ, hdenU, hdenW, (omegaProd_pos hq2 (e / 2)).ne',
    (omegaProd_pos hq2 (Module.finrank K V / 2 - e / 2)).ne']
end Counting

end QuadraticForm
