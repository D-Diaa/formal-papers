module

public import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
public import PaperLib.Geometry.Hodge.AeppliCurrent
public import PaperLib.Geometry.Hodge.DdbarDecomposition

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Dolbeault Cup Pairing, Hodge–Riemann Forms, and Algebraic Lefschetz Decomposition

Pointwise Hodge–Riemann cones on finite-dimensional complex normed spaces and global Dolbeault
cohomological cup-product, Lefschetz, primitive, and Hermitian intersection pairings on compact
complex manifolds:

## Main declarations

- `stdComplexEnd`, `TypeForm`, `pointwiseWedgePow`, `pointwiseLefschetzMap`,
  `IsPointwiseLefschetz`, `IsPointwiseHodgeRiemann`, `IsPointwiseHodgeRiemann.wedge_kahler_sq`.
- `integralComplexTopForm`, `dolbeaultTopIntegral`, `dolbeaultTopIntegral_mk`.
- `dolbeaultCup`, `dolbeaultCast`, `dolbeaultLefschetzMap`, `dolbeaultPrimitiveSubspace`,
  `dolbeaultLefschetzConeRange`, `dolbeaultHodgeRiemannPairing`,
  `dolbeaultHodgeRiemannPairing_conj_symm`, `dolbeaultHodgeRiemannPairing_cone_primitive_eq_zero`,
  `dolbeault_isCompl_of_lefschetz`.
- `kahlerBottChernForm`, `kahlerDolbeaultClass`, `kahlerWedgeBottChernForm`,
  `kahlerWedgeDolbeaultClass`, `isStrictlyPosPPForm_kahlerBottChernForm_fiber`.
-/

public section

noncomputable section

open ContinuousLinearMap Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace ComplexGeometry

universe u v

/-! ### 1. Pointwise Lefschetz and Hodge–Riemann Cones -/

section PointwiseCone

open ContinuousAlternatingMap

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Canonical real-linear complex-structure endomorphism `v ↦ i • v` on a complex normed space. -/
def stdComplexEnd : E →L[ℝ] E :=
  Complex.I • ContinuousLinearMap.id ℝ E

theorem stdComplexEnd_def : stdComplexEnd E = Complex.I • ContinuousLinearMap.id ℝ E := by rfl

@[simp]
theorem stdComplexEnd_apply (v : E) : stdComplexEnd E v = Complex.I • v := by rfl

/-- Constant-coefficient `(p, q)`-forms on `E` as a `ℂ`-submodule of alternating `(p + q)`-forms. -/
def TypeForm (p q : ℕ) : Submodule ℂ (E [⋀^Fin (p + q)]→L[ℝ] ℂ) where
  carrier := { α | α.IsOfType (stdComplexEnd E) p q }
  add_mem' hα hβ := hα.add hβ
  zero_mem' := isOfType_zero_iff.mpr rfl
  smul_mem' c _ hα := hα.smul c

@[simp]
theorem mem_typeForm_iff (p q : ℕ) (α : E [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    α ∈ TypeForm E p q ↔ α.IsOfType (stdComplexEnd E) p q := by rfl

variable {E}

/-- Iterated exterior power `τ^k` of a constant-coefficient `2`-form `τ` on `E`. -/
def pointwiseWedgePow (τ : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) : E [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
  TauCeti.wedgeTwoProd (fun _ : Fin k ↦ τ)

theorem pointwiseWedgePow_def (τ : E [⋀^Fin 2]→L[ℝ] ℂ) (k : ℕ) :
    pointwiseWedgePow τ k = TauCeti.wedgeTwoProd (fun _ : Fin k ↦ τ) := by rfl

@[simp]
theorem pointwiseWedgePow_zero (τ : E [⋀^Fin 2]→L[ℝ] ℂ) :
    pointwiseWedgePow τ 0 = TauCeti.constForm 1 := by rfl

theorem pointwiseWedgePow_add (τ : E [⋀^Fin 2]→L[ℝ] ℂ) (a b : ℕ) :
    pointwiseWedgePow τ (a + b) =
      TauCeti.castForm (by omega)
        (TauCeti.wedgeC (pointwiseWedgePow τ a) (pointwiseWedgePow τ b)) := by
  have hs : ∀ m, TauCeti.GradedEvenForm.single m (pointwiseWedgePow τ m) =
      (TauCeti.GradedEvenForm.single 1 τ) ^ m := fun m ↦ by
    rw [pointwiseWedgePow_def, ← TauCeti.GradedEvenForm.prod_single_one]; simp
  have h := congrArg (fun x : TauCeti.GradedEvenForm E ↦ x.coeff (a + b))
    (pow_add (TauCeti.GradedEvenForm.single 1 τ) a b)
  rwa [← hs (a + b), ← hs a, ← hs b, TauCeti.GradedEvenForm.single_mul_single,
    TauCeti.GradedEvenForm.single_coeff_self, TauCeti.GradedEvenForm.single_coeff_self] at h

private lemma isOfType_pointwiseWedgePow {τ : E [⋀^Fin 2]→L[ℝ] ℂ}
    (hτ : τ.IsOfType (stdComplexEnd E) 1 1) (k : ℕ) :
    (pointwiseWedgePow τ k).IsOfType (stdComplexEnd E) k k := by
  induction k with
  | zero => exact isOfType_zero_zero _ _
  | succ k ih =>
    rw [pointwiseWedgePow_def, TauCeti.wedgeTwoProd_succ, TauCeti.isOfType_castForm_iff]
    exact TauCeti.isOfType_wedgeC ih hτ

private lemma conjForm_castForm_aux {a b : ℕ} (h : a = b) (α : E [⋀^Fin a]→L[ℝ] ℂ) :
    TauCeti.conjForm (TauCeti.castForm h α) = TauCeti.castForm h (TauCeti.conjForm α) := by
  subst h; rfl

private lemma conjForm_pointwiseWedgePow {τ : E [⋀^Fin 2]→L[ℝ] ℂ}
    (hτ : TauCeti.conjForm τ = τ) (k : ℕ) :
    TauCeti.conjForm (pointwiseWedgePow τ k) = pointwiseWedgePow τ k := by
  induction k with
  | zero => ext; simp [pointwiseWedgePow_zero]
  | succ k ih =>
    have hcomp : ((fun _ : Fin (k + 1) ↦ τ) ∘ Fin.castSucc) = (fun _ : Fin k ↦ τ) := rfl
    rw [pointwiseWedgePow_def, TauCeti.wedgeTwoProd_succ, conjForm_castForm_aux,
      TauCeti.conjForm_wedgeC, hcomp, ← pointwiseWedgePow_def, ih, hτ]

variable (E) in
/-- Pointwise Lefschetz multiplication `α ↦ α ∧ Ω` from `TypeForm E p q` to
`TypeForm E (finrank ℂ E - q) (finrank ℂ E - p)` when `p + q + k = finrank ℂ E`. -/
def pointwiseLefschetzMap (p q k : ℕ) (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ)
    (hΩ : Ω.IsOfType (stdComplexEnd E) k k) (hpq : p + q + k = Module.finrank ℂ E) :
    TypeForm E p q →ₗ[ℂ] TypeForm E (Module.finrank ℂ E - q) (Module.finrank ℂ E - p) where
  toFun α := ⟨TauCeti.castForm (by omega) (TauCeti.wedgeC α.1 Ω), by
    rw [mem_typeForm_iff, TauCeti.isOfType_castForm_iff]
    have h := TauCeti.isOfType_wedgeC α.2 hΩ
    rwa [show p + k = Module.finrank ℂ E - q by omega,
      show q + k = Module.finrank ℂ E - p by omega] at h⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem coe_pointwiseLefschetzMap_apply (p q k : ℕ) (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ)
    (hΩ : Ω.IsOfType (stdComplexEnd E) k k) (hpq : p + q + k = Module.finrank ℂ E)
    (α : TypeForm E p q) :
    (pointwiseLefschetzMap E p q k Ω hΩ hpq α).1 =
      TauCeti.castForm (by omega) (TauCeti.wedgeC α.1 Ω) := by rfl

variable [FiniteDimensional ℂ E]

variable (E) in
/-- `Ω` is a **pointwise Lefschetz `(k, k)`-form** for `(p, q)` when `p + q + k = finrank ℂ E`
and `pointwiseLefschetzMap E p q k Ω` is bijective. -/
def IsPointwiseLefschetz (p q k : ℕ) (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ) : Prop :=
  ∃ (hΩ : Ω.IsOfType (stdComplexEnd E) k k) (hpq : p + q + k = Module.finrank ℂ E),
    Function.Bijective (pointwiseLefschetzMap E p q k Ω hΩ hpq)

omit [FiniteDimensional ℂ E] in
theorem isPointwiseLefschetz_iff (p q k : ℕ) (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ) :
    IsPointwiseLefschetz E p q k Ω ↔
      ∃ (hΩ : Ω.IsOfType (stdComplexEnd E) k k) (hpq : p + q + k = Module.finrank ℂ E),
        Function.Bijective (pointwiseLefschetzMap E p q k Ω hΩ hpq) := Iff.rfl

variable (E) in
/-- **Dinh–Nguyên pointwise Hodge–Riemann cone** for bidegree `(p, q)` relative to a strictly
positive `(1, 1)`-form `τ` on `E`: `Ω` is a real `(k, k)`-form admitting a continuous path
`γ : [0, 1] → Ω^{k,k}_ℝ(E)` from `Ω` to `τ^k` such that `γ(t) ∧ τ^{2r}` is pointwise Lefschetz for
`(p - r, q - r)` for all `t ∈ [0, 1]` and `0 ≤ r ≤ min p q`. -/
def IsPointwiseHodgeRiemann (τ : E [⋀^Fin 2]→L[ℝ] ℂ) (p q k : ℕ)
    (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ) : Prop :=
  TauCeti.IsStrictlyPosPPForm (stdComplexEnd E) 1 τ ∧
    Ω.IsOfType (stdComplexEnd E) k k ∧ TauCeti.conjForm Ω = Ω ∧
    p + q + k = Module.finrank ℂ E ∧
    ∃ γ : ℝ → E [⋀^Fin (2 * k)]→L[ℝ] ℂ,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = Ω ∧ γ 1 = pointwiseWedgePow τ k ∧
        (∀ t ∈ Icc 0 1, (γ t).IsOfType (stdComplexEnd E) k k ∧ TauCeti.conjForm (γ t) = γ t) ∧
        ∀ t ∈ Icc 0 1, ∀ r ≤ min p q,
          IsPointwiseLefschetz E (p - r) (q - r) (k + 2 * r)
            (TauCeti.castForm (by omega) (TauCeti.wedgeC (γ t) (pointwiseWedgePow τ (2 * r))))

omit [FiniteDimensional ℂ E] in
theorem isPointwiseHodgeRiemann_iff (τ : E [⋀^Fin 2]→L[ℝ] ℂ) (p q k : ℕ)
    (Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ) :
    IsPointwiseHodgeRiemann E τ p q k Ω ↔
      TauCeti.IsStrictlyPosPPForm (stdComplexEnd E) 1 τ ∧
        Ω.IsOfType (stdComplexEnd E) k k ∧ TauCeti.conjForm Ω = Ω ∧
        p + q + k = Module.finrank ℂ E ∧
        ∃ γ : ℝ → E [⋀^Fin (2 * k)]→L[ℝ] ℂ,
          ContinuousOn γ (Icc 0 1) ∧ γ 0 = Ω ∧ γ 1 = pointwiseWedgePow τ k ∧
            (∀ t ∈ Icc 0 1, (γ t).IsOfType (stdComplexEnd E) k k ∧ TauCeti.conjForm (γ t) = γ t) ∧
            ∀ t ∈ Icc 0 1, ∀ r ≤ min p q,
              IsPointwiseLefschetz E (p - r) (q - r) (k + 2 * r)
                (TauCeti.castForm (by omega)
                  (TauCeti.wedgeC (γ t) (pointwiseWedgePow τ (2 * r)))) := Iff.rfl

private lemma continuous_wedgeC_right_finDim {a b m : ℕ} (h : a + b = m)
    (β : E [⋀^Fin b]→L[ℝ] ℂ) :
    Continuous (fun α : E [⋀^Fin a]→L[ℝ] ℂ ↦ TauCeti.castForm h (TauCeti.wedgeC α β)) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let r := Module.finBasis ℝ E
  let ev : (E [⋀^Fin a]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin a → Fin (Module.finrank ℝ E)) → ℂ) :=
    { toFun := fun φ idx ↦ φ (fun i ↦ r (idx i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ; ext v
    have hv : v = fun i ↦ ∑ j, (r.repr (v i) j) • r j := funext fun i ↦ (r.sum_repr (v i)).symm
    rw [hv]
    change φ.toMultilinearMap (fun i ↦ ∑ j, (r.repr (v i) j) • r j) = 0
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    have h0 : φ (fun i ↦ r (idx i)) = 0 := congrFun hφ idx
    change (∏ i, r.repr (v i) (idx i)) • φ (fun i ↦ r (idx i)) = 0
    rw [h0, smul_zero]
  have _ : FiniteDimensional ℝ (E [⋀^Fin a]→L[ℝ] ℂ) := Module.Finite.of_injective ev hev
  let L : (E [⋀^Fin a]→L[ℝ] ℂ) →ₗ[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
    { toFun := fun α ↦ TauCeti.castForm h (TauCeti.wedgeC α β)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c _ ↦ by simp }
  exact L.continuous_of_finiteDimensional

omit [FiniteDimensional ℂ E] in
private lemma fin2_add_left (δ : E [⋀^Fin 2]→L[ℝ] ℂ) (a₁ a₂ b : E) :
    δ ![a₁ + a₂, b] = δ ![a₁, b] + δ ![a₂, b] := by
  have h := δ.toAlternatingMap.map_update_add ![a₁, b] 0 a₁ a₂
  have u0 : Function.update ![a₁, b] 0 (a₁ + a₂) = ![a₁ + a₂, b] := by ext i; fin_cases i <;> rfl
  have u1 : Function.update ![a₁, b] 0 a₁ = ![a₁, b] := by ext i; fin_cases i <;> rfl
  have u2 : Function.update ![a₁, b] 0 a₂ = ![a₂, b] := by ext i; fin_cases i <;> rfl
  simpa [u0, u1, u2] using h

omit [FiniteDimensional ℂ E] in
private lemma fin2_add_right (δ : E [⋀^Fin 2]→L[ℝ] ℂ) (a b₁ b₂ : E) :
    δ ![a, b₁ + b₂] = δ ![a, b₁] + δ ![a, b₂] := by
  have hs₁ : δ ![a, b₁ + b₂] = -δ ![b₁ + b₂, a] := by
    simpa using δ.toAlternatingMap.map_swap ![b₁ + b₂, a] (by decide : (0 : Fin 2) ≠ 1)
  have hs₂ : δ ![b₁, a] = -δ ![a, b₁] := by
    simpa using δ.toAlternatingMap.map_swap ![a, b₁] (by decide : (0 : Fin 2) ≠ 1)
  have hs₃ : δ ![b₂, a] = -δ ![a, b₂] := by
    simpa using δ.toAlternatingMap.map_swap ![a, b₂] (by decide : (0 : Fin 2) ≠ 1)
  rw [hs₁, fin2_add_left, hs₂, hs₃]; abel

omit [FiniteDimensional ℂ E] in
private lemma fin2_neg_right (δ : E [⋀^Fin 2]→L[ℝ] ℂ) (a b : E) :
    δ ![a, -b] = -δ ![a, b] := by
  have h0 : δ ![a, 0] = 0 := by
    have h := fin2_add_right δ a 0 0; rw [zero_add] at h; linear_combination -h
  have hb := fin2_add_right δ a (-b) b
  rw [neg_add_cancel, h0] at hb; linear_combination -hb

omit [FiniteDimensional ℂ E] in
private lemma conjForm_strictlyPosOne {τ : E [⋀^Fin 2]→L[ℝ] ℂ}
    (hτ : TauCeti.IsStrictlyPosPPForm (stdComplexEnd E) 1 τ) :
    TauCeti.conjForm τ = τ := by
  have him : ∀ u : E, (τ ![u, Complex.I • u]).im = 0 := fun u ↦ by
    have h := (hτ.1.2 ![u]).1
    simpa [TauCeti.interleaveJ_one, stdComplexEnd_apply] using h
  let δ := TauCeti.conjForm τ - τ
  have hδ_type : δ.IsOfType (stdComplexEnd E) 1 1 :=
    (TauCeti.isOfType_conjForm hτ.1.1).sub hτ.1.1
  have hδ_diag : ∀ u : E, δ ![u, Complex.I • u] = 0 := fun u ↦ by
    simp [δ, TauCeti.conjForm_apply, Complex.conj_eq_iff_im.mpr (him u)]
  have hδ_J : ∀ u v : E, δ ![Complex.I • u, Complex.I • v] = δ ![u, v] := fun u v ↦ by
    have h := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ ↦ A ![u, Complex.I • v])
      hδ_type.alternatingDerivation_eq
    simp only [Nat.cast_one, sub_self, zero_mul, zero_smul, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two,
      stdComplexEnd_apply, smul_smul, Complex.I_mul_I, neg_one_smul] at h
    rw [fin2_neg_right, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  have hδ0 : δ = 0 := by
    ext x
    have hx : x = ![x 0, x 1] := (FinVec.etaExpand_eq x).symm
    rw [hx]
    set u := x 0
    set v := x 1
    have hp1 := hδ_diag (u + (-Complex.I) • v)
    have h1_exp : δ ![u + (-Complex.I) • v, Complex.I • (u + (-Complex.I) • v)] =
        δ ![u, Complex.I • u] + δ ![(-Complex.I) • v, Complex.I • ((-Complex.I) • v)] +
          δ ![u, v] + δ ![(-Complex.I) • v, Complex.I • u] := by
      have hIv : Complex.I • ((-Complex.I) • v) = v := by simp [smul_smul]
      calc δ ![u + (-Complex.I) • v, Complex.I • (u + (-Complex.I) • v)]
          = δ ![u + (-Complex.I) • v, Complex.I • u + v] := by rw [smul_add, hIv]
        _ = δ ![u, Complex.I • u + v] + δ ![(-Complex.I) • v, Complex.I • u + v] :=
            fin2_add_left δ _ _ _
        _ = (δ ![u, Complex.I • u] + δ ![u, v]) +
              (δ ![(-Complex.I) • v, Complex.I • u] + δ ![(-Complex.I) • v, v]) := by
            rw [fin2_add_right, fin2_add_right]
        _ = _ := by rw [hIv]; abel
    rw [hδ_diag u, hδ_diag ((-Complex.I) • v), zero_add, zero_add] at h1_exp
    have hswap : δ ![(-Complex.I) • v, Complex.I • u] = δ ![u, v] := by
      have hs : δ ![(-Complex.I) • v, Complex.I • u] = -δ ![Complex.I • u, (-Complex.I) • v] := by
        simpa using δ.toAlternatingMap.map_swap ![Complex.I • u, (-Complex.I) • v]
          (by decide : (0 : Fin 2) ≠ 1)
      have hn : δ ![Complex.I • u, (-Complex.I) • v] = -δ ![Complex.I • u, Complex.I • v] := by
        simpa [neg_smul] using fin2_neg_right δ (Complex.I • u) (Complex.I • v)
      rw [hs, hn, _root_.neg_neg, hδ_J]
    rw [hswap] at h1_exp
    rw [h1_exp] at hp1
    have htwo : (2 : ℂ) • δ ![u, v] = 0 := by simpa [two_smul] using hp1
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  exact sub_eq_zero.mp hδ0

omit [FiniteDimensional ℂ E] in
private lemma wedgeC_castForm_right_aux {a b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (α : E [⋀^Fin a]→L[ℝ] ℂ) (β : E [⋀^Fin b₁]→L[ℝ] ℂ) :
    TauCeti.wedgeC α (TauCeti.castForm hb β) =
      TauCeti.castForm (by omega) (TauCeti.wedgeC α β) := by
  subst hb; simp [TauCeti.castForm_refl]

omit [FiniteDimensional ℂ E] in
private lemma wedgeC_castForm_left_aux {a₁ a₂ b : ℕ} (ha : a₁ = a₂)
    (α : E [⋀^Fin a₁]→L[ℝ] ℂ) (β : E [⋀^Fin b]→L[ℝ] ℂ) :
    TauCeti.wedgeC (TauCeti.castForm ha α) β =
      TauCeti.castForm (by omega) (TauCeti.wedgeC α β) := by
  subst ha; simp [TauCeti.castForm_refl]

omit [FiniteDimensional ℂ E] in
private lemma isPointwiseLefschetz_castForm {p q k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {Ω : E [⋀^Fin (2 * k₁)]→L[ℝ] ℂ} (h : IsPointwiseLefschetz E p q k₁ Ω) :
    IsPointwiseLefschetz E p q k₂ (TauCeti.castForm (by omega) Ω) := by
  subst hk; simpa [TauCeti.castForm_refl] using h

omit [FiniteDimensional ℂ E] in
private lemma pointwiseWedgePow_eq_add {a b m : ℕ} (hm : m = a + b) (τ : E [⋀^Fin 2]→L[ℝ] ℂ) :
    pointwiseWedgePow τ m =
      TauCeti.castForm (by omega : 2 * a + 2 * b = 2 * m)
        (TauCeti.wedgeC (pointwiseWedgePow τ a) (pointwiseWedgePow τ b)) := by
  subst hm; exact pointwiseWedgePow_add τ a b

/-- If `Ω` lies in the pointwise Hodge–Riemann cone for `(p, q)` with `1 ≤ p` and `1 ≤ q`, then
`Ω ∧ τ^2` lies in the pointwise Hodge–Riemann cone for `(p - 1, q - 1)`. -/
theorem IsPointwiseHodgeRiemann.wedge_kahler_sq {τ : E [⋀^Fin 2]→L[ℝ] ℂ} {p q k : ℕ}
    {Ω : E [⋀^Fin (2 * k)]→L[ℝ] ℂ} (hHR : IsPointwiseHodgeRiemann E τ p q k Ω)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsPointwiseHodgeRiemann E τ (p - 1) (q - 1) (k + 2)
      (TauCeti.castForm (by omega) (TauCeti.wedgeC Ω (pointwiseWedgePow τ 2))) := by
  rcases hHR with ⟨hτ, hΩ_type, hΩ_real, hpq, γ, hγ_cont, hγ0, hγ1, hγ_tr, hγ_lef⟩
  have hτ_real : TauCeti.conjForm τ = τ := conjForm_strictlyPosOne hτ
  let γ' : ℝ → E [⋀^Fin (2 * (k + 2))]→L[ℝ] ℂ := fun t ↦
    TauCeti.castForm (by omega) (TauCeti.wedgeC (γ t) (pointwiseWedgePow τ 2))
  refine ⟨hτ, ?_, ?_, by omega, γ', ?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.isOfType_castForm_iff]
    exact TauCeti.isOfType_wedgeC hΩ_type (isOfType_pointwiseWedgePow hτ.1.1 2)
  · rw [conjForm_castForm_aux, TauCeti.conjForm_wedgeC, hΩ_real,
      conjForm_pointwiseWedgePow hτ_real 2]
  · exact (continuous_wedgeC_right_finDim (by omega) (pointwiseWedgePow τ 2)).comp_continuousOn
      hγ_cont
  · simp [γ', hγ0]
  · simp only [γ', hγ1, pointwiseWedgePow_add τ k 2]
  · intro t ht
    refine ⟨(TauCeti.isOfType_castForm_iff _ _).mpr
      (TauCeti.isOfType_wedgeC (hγ_tr t ht).1 (isOfType_pointwiseWedgePow hτ.1.1 2)), ?_⟩
    rw [conjForm_castForm_aux, TauCeti.conjForm_wedgeC, (hγ_tr t ht).2,
      conjForm_pointwiseWedgePow hτ_real 2]
  · intro t ht r hr
    have hL := hγ_lef t ht (r + 1) (by omega)
    have hpow := pointwiseWedgePow_eq_add (by omega : 2 * (r + 1) = 2 + 2 * r) τ
    have hform_eq : TauCeti.castForm (by omega : 2 * (k + 2) + 2 * (2 * r) = 2 * (k + 2 + 2 * r))
        (TauCeti.wedgeC (γ' t) (pointwiseWedgePow τ (2 * r))) =
        TauCeti.castForm (by omega : 2 * (k + 2 * (r + 1)) = 2 * (k + 2 + 2 * r))
          (TauCeti.castForm (by omega : 2 * k + 2 * (2 * (r + 1)) = 2 * (k + 2 * (r + 1)))
            (TauCeti.wedgeC (γ t) (pointwiseWedgePow τ (2 * (r + 1))))) := by
      dsimp only [γ']
      rw [wedgeC_castForm_left_aux, hpow, wedgeC_castForm_right_aux]
      ext v; simp only [TauCeti.castForm_apply]
      exact TauCeti.wedgeC_assoc (γ t) (pointwiseWedgePow τ 2) (pointwiseWedgePow τ (2 * r))
        (v ∘ Fin.cast (by omega))
    rw [hform_eq, show p - 1 - r = p - (r + 1) by omega, show q - 1 - r = q - (r + 1) by omega]
    exact isPointwiseLefschetz_castForm (by omega) hL

end PointwiseCone

/-! ### 2. Complex Top-Form Integration and Dolbeault Stokes Descent -/

section DolbeaultTopIntegral

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Canonical `ℂ`-valued integral of a smooth complex `2n`-form on a complex `n`-manifold. -/
def integralComplexTopForm {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * n)) : ℂ :=
  let o := (TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  (TauCeti.integralTopForm o (SmoothForm.mapCoeff Complex.reCLM φ).1 : ℂ) +
    Complex.I * (TauCeti.integralTopForm o (SmoothForm.mapCoeff Complex.imCLM φ).1 : ℂ)

theorem integralComplexTopForm_def {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * n)) :
    integralComplexTopForm hn φ =
      (TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.mapCoeff Complex.reCLM φ).1 : ℂ) +
      Complex.I * (TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.mapCoeff Complex.imCLM φ).1 : ℂ) := by rfl

@[simp]
theorem integralComplexTopForm_ofReal {n : ℕ} (hn : Module.finrank ℂ E = n)
    (σ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    integralComplexTopForm hn (SmoothForm.mapCoeff Complex.ofRealCLM σ) =
      (TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        σ.1 : ℂ) := by
  have hre : SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mapCoeff Complex.ofRealCLM σ) = σ := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mapCoeff_comp]
    have hc : Complex.reCLM.comp Complex.ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [hc, SmoothForm.mapCoeff_id, LinearMap.id_apply]
  have him : SmoothForm.mapCoeff Complex.imCLM (SmoothForm.mapCoeff Complex.ofRealCLM σ) = 0 := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mapCoeff_comp]
    have hc : Complex.imCLM.comp Complex.ofRealCLM = 0 := by ext; simp
    rw [hc]; ext x v; simp
  rw [integralComplexTopForm_def, hre, him, ZeroMemClass.coe_zero,
    TauCeti.integralTopForm_zero, Complex.ofReal_zero, mul_zero, add_zero]

@[simp]
theorem integralComplexTopForm_conj {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * n)) :
    integralComplexTopForm hn (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      conj (integralComplexTopForm hn φ) := by
  have hre : SmoothForm.mapCoeff Complex.reCLM
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      SmoothForm.mapCoeff Complex.reCLM φ := by
    ext x v; simp
  have him : SmoothForm.mapCoeff Complex.imCLM
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      -SmoothForm.mapCoeff Complex.imCLM φ := by
    ext x v; simp
  have hneg : ∀ (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)))
      (ψ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)),
      TauCeti.integralTopForm o (-ψ).1 = -TauCeti.integralTopForm o ψ.1 := fun o ψ ↦ by
    have heq : (-ψ).1 = (-1 : ℝ) • ψ.1 := by ext x v; simp
    rw [heq, TauCeti.integralTopForm_smul, neg_one_mul]
  rw [integralComplexTopForm_def, integralComplexTopForm_def, hre, him, hneg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

section CompactStokes

variable [CompactSpace M]

/-- Bundled `ℂ`-linear top-form integral on a compact complex `n`-manifold. -/
def integralComplexTopFormₗ {n : ℕ} (hn : Module.finrank ℂ E = n) :
    SmoothForm 𝓘(ℝ, E) M ℂ (2 * n) →ₗ[ℂ] ℂ where
  toFun := integralComplexTopForm hn
  map_add' φ ψ := by
    have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    set o := (TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    rw [integralComplexTopForm_def, integralComplexTopForm_def, integralComplexTopForm_def,
      map_add, map_add, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
      TauCeti.integralTopForm_add_of_compactSpace o
        ((SmoothForm.mapCoeff Complex.reCLM φ).isSmoothForm.of_le bot_le)
        ((SmoothForm.mapCoeff Complex.reCLM ψ).isSmoothForm.of_le bot_le),
      TauCeti.integralTopForm_add_of_compactSpace o
        ((SmoothForm.mapCoeff Complex.imCLM φ).isSmoothForm.of_le bot_le)
        ((SmoothForm.mapCoeff Complex.imCLM ψ).isSmoothForm.of_le bot_le)]
    push_cast; ring
  map_smul' c φ := by
    have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    set o := (TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    have hre : (SmoothForm.mapCoeff Complex.reCLM (c • φ)).1 =
        c.re • (SmoothForm.mapCoeff Complex.reCLM φ).1 -
          c.im • (SmoothForm.mapCoeff Complex.imCLM φ).1 := by
      rw [SmoothForm.coe_mapCoeff, SmoothForm.smul_toRoughForm]
      ext x v
      simp [Complex.mul_re, sub_eq_add_neg]
    have him : (SmoothForm.mapCoeff Complex.imCLM (c • φ)).1 =
        c.re • (SmoothForm.mapCoeff Complex.imCLM φ).1 +
          c.im • (SmoothForm.mapCoeff Complex.reCLM φ).1 := by
      rw [SmoothForm.coe_mapCoeff, SmoothForm.smul_toRoughForm]
      ext x v
      simp [Complex.mul_im]
    have hsub : ∀ (a b : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)),
        TauCeti.integralTopForm o (c.re • a.1 - c.im • b.1) =
          c.re * TauCeti.integralTopForm o a.1 - c.im * TauCeti.integralTopForm o b.1 :=
      fun a b ↦ by
        rw [sub_eq_add_neg, ← neg_smul,
          TauCeti.integralTopForm_add_of_compactSpace o
            ((a.isSmoothForm.smul c.re).of_le bot_le)
            ((b.isSmoothForm.smul (-c.im)).of_le bot_le),
          TauCeti.integralTopForm_smul, TauCeti.integralTopForm_smul]
        ring
    have hadd : ∀ (a b : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)),
        TauCeti.integralTopForm o (c.re • a.1 + c.im • b.1) =
          c.re * TauCeti.integralTopForm o a.1 + c.im * TauCeti.integralTopForm o b.1 :=
      fun a b ↦ by
        rw [TauCeti.integralTopForm_add_of_compactSpace o
          ((a.isSmoothForm.smul c.re).of_le bot_le)
          ((b.isSmoothForm.smul c.im).of_le bot_le),
          TauCeti.integralTopForm_smul, TauCeti.integralTopForm_smul]
    rw [integralComplexTopForm_def, integralComplexTopForm_def, hre, him, hsub, hadd,
      RingHom.id_apply, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring

@[simp]
theorem integralComplexTopFormₗ_apply {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * n)) :
    integralComplexTopFormₗ hn φ = integralComplexTopForm hn φ := by rfl

variable [T2Space M]

private lemma integralTopForm_mem_exactForms_pos {m : ℕ} (hm : 0 < m)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m))
    {ψ : SmoothForm 𝓘(ℝ, E) M ℝ m} (hψ : ψ ∈ TauCeti.exactForms 𝓘(ℝ, E) M m) :
    TauCeti.integralTopForm o ψ.1 = 0 := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  cases m with
  | zero => omega
  | succ k =>
    rw [TauCeti.exactForms_succ, LinearMap.mem_range] at hψ
    obtain ⟨η, rfl⟩ := hψ
    rw [TauCeti.mextDerivₗ_apply]
    exact TauCeti.integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma eq_zero_of_mem_complexExactForms_zero {d : ℕ} (hd : d = 0)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ d} (hφ : φ ∈ TauCeti.complexExactForms 𝓘(ℝ, E) M d) :
    φ = 0 := by
  subst hd
  rwa [TauCeti.complexExactForms_zero, Submodule.mem_bot] at hφ

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma mem_complexExactForms_of_cast_eq_mextDeriv {a b : ℕ} (hab : b = a + 1)
    (ψ : SmoothForm 𝓘(ℝ, E) M ℂ a) (ξ : SmoothForm 𝓘(ℝ, E) M ℂ b)
    (h : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab ξ =
      TauCeti.mextDerivₗ 𝓘(ℝ, E) a ψ) :
    ξ ∈ TauCeti.complexExactForms 𝓘(ℝ, E) M b := by
  subst hab
  rw [TauCeti.complexExactForms_succ, LinearMap.mem_range]
  refine ⟨ψ, ?_⟩
  rw [TauCeti.complexMextDerivₗ_apply]
  exact h.symm

/-- Stokes vanishing on compact Hausdorff complex manifolds: every `d`-exact complex `2n`-form
integrates to `0`. -/
theorem integralComplexTopForm_mem_complexExactForms {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * n)} (hφ : φ ∈ TauCeti.complexExactForms 𝓘(ℝ, E) M (2 * n)) :
    integralComplexTopForm hn φ = 0 := by
  cases n with
  | zero =>
    rw [eq_zero_of_mem_complexExactForms_zero rfl hφ, ← integralComplexTopFormₗ_apply, map_zero]
  | succ m =>
    have hex := (TauCeti.mem_complexExactForms_iff_realPart_imaginaryPart 𝓘(ℝ, E) φ).mp hφ
    rw [integralComplexTopForm_def,
      integralTopForm_mem_exactForms_pos (by omega) _ hex.1,
      integralTopForm_mem_exactForms_pos (by omega) _ hex.2]
    simp

/-- Top-bidegree Dolbeault Stokes vanishing: every `∂bar`-exact `(n, n)`-form is `d`-exact (since
`∂` vanishes on `(n, n - 1)`-forms by bidegree overflow `n + 1 > n`) and hence integrates to `0`. -/
theorem integralComplexTopForm_mem_dolbeaultExactForms {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) n n}
    (hφ : φ ∈ TauCeti.Dolbeault.exactForms E M ℂ n n) :
    integralComplexTopForm hn
      (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (by omega : n + n = 2 * n) φ.1) = 0 := by
  cases n with
  | zero =>
    rw [TauCeti.Dolbeault.exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]; simp [← integralComplexTopFormₗ_apply]
  | succ m =>
    obtain ⟨ψ, hψ⟩ := (TauCeti.Dolbeault.mem_exactForms_succ (m + 1) m φ).mp hφ
    have hψ_type : ψ.1.IsOfType (ofComplexManifold E M) (m + 1) m :=
      ((ofComplexManifold E M).mem_typeForms (m + 1) m ψ.1).mp ψ.2
    have hdel_zero : (ofComplexManifold E M).del ψ.1 = 0 :=
      hψ_type.del.eq_zero_of_finrank_lt_left (by omega)
    have hdψ : TauCeti.mextDerivₗ 𝓘(ℝ, E) ((m + 1) + m) ψ.1 = φ.1 := by
      rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hdel_zero, zero_add, hψ]
    refine integralComplexTopForm_mem_complexExactForms hn ?_
    refine mem_complexExactForms_of_cast_eq_mextDeriv
      (by omega : 2 * (m + 1) = ((m + 1) + m) + 1) ψ.1 _ ?_
    rw [SmoothForm.cast_cast, ← hdψ]
    rfl

private def closedTopIntegralₗ {n : ℕ} (hn : Module.finrank ℂ E = n) :
    TauCeti.Dolbeault.closedForms E M ℂ n n →ₗ[ℂ] ℂ :=
  (integralComplexTopFormₗ hn).comp
    ((LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
      (by omega : n + n = 2 * n)).toLinearMap.comp
      (((ofComplexManifold E M).typeForms (F := ℂ) n n).subtype.comp
        (TauCeti.Dolbeault.closedForms E M ℂ n n).subtype))

/-- Local `HasQuotient` instance on `∂bar`-closed `(p, q)`-forms. -/
local instance instHasQuotientDolbeaultClosedDP (p q : ℕ) :
    HasQuotient ↥(TauCeti.Dolbeault.closedForms E M ℂ p q)
      (Submodule ℂ ↥(TauCeti.Dolbeault.closedForms E M ℂ p q)) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(TauCeti.Dolbeault.closedForms E M ℂ p q))

/-- Canonical `ℂ`-linear top-degree integral `H^{n, n}_{∂bar}(M; ℂ) →ₗ[ℂ] ℂ` on a compact Hausdorff
complex `n`-manifold. -/
def dolbeaultTopIntegral {n : ℕ} (hn : Module.finrank ℂ E = n) :
    TauCeti.dolbeaultCohomology E M ℂ n n →ₗ[ℂ] ℂ :=
  Submodule.liftQ
    ((TauCeti.Dolbeault.exactForms E M ℂ n n).comap
      (TauCeti.Dolbeault.closedForms E M ℂ n n).subtype)
    (closedTopIntegralₗ hn)
    (fun φ hφ ↦ by
      have hcast_eq : LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
          (by omega : n + n = 2 * n) φ.1.1 =
          LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
            (by omega : n + n = 2 * n) φ.1.1 := by
        have h : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a),
            LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab η =
              LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab η := by
          rintro a _ rfl _; rfl
        exact h _ _ _ _
      change integralComplexTopFormₗ hn
        (LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
          (by omega : n + n = 2 * n) φ.1.1) = 0
      rw [hcast_eq, integralComplexTopFormₗ_apply]
      exact integralComplexTopForm_mem_dolbeaultExactForms hn hφ) ∘ₗ
    (TauCeti.dolbeaultCohomology.quotientEquiv (E := E) (M := M) (F := ℂ) n n).symm.toLinearMap

@[simp]
theorem dolbeaultTopIntegral_mk {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : TauCeti.Dolbeault.closedForms E M ℂ n n) :
    dolbeaultTopIntegral hn (TauCeti.dolbeaultCohomology.mk n n φ) =
      integralComplexTopForm hn
        (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
          (by omega : n + n = 2 * n) φ.1.1) := by
  have hcast_eq : LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
      (by omega : n + n = 2 * n) φ.1.1 =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (by omega : n + n = 2 * n) φ.1.1 := by
    have h : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a),
        LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab η =
          LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab η := by
      rintro a _ rfl _; rfl
    exact h _ _ _ _
  rw [dolbeaultTopIntegral, ← TauCeti.dolbeaultCohomology.quotientEquiv_mk n n φ,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply]
  change integralComplexTopFormₗ hn
    (LinearEquiv.cast (R := ℂ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
      (by omega : n + n = 2 * n) φ.1.1) = _
  rw [hcast_eq, integralComplexTopFormₗ_apply]

end CompactStokes

end DolbeaultTopIntegral

/-! ### 3. Dolbeault Cup Product, Lefschetz Operator, Primitive Subspace, and Hermitian Pairing -/

section DolbeaultCupAndPairing

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Scalar `ℂ`-bilinear cup product on Dolbeault cohomology induced by exterior multiplication. -/
def dolbeaultCup (p q r s : ℕ) :
    TauCeti.dolbeaultCohomology E M ℂ p q →ₗ[ℂ]
      TauCeti.dolbeaultCohomology E M ℂ r s →ₗ[ℂ]
        TauCeti.dolbeaultCohomology E M ℂ (p + r) (q + s) :=
  TauCeti.dolbeaultCohomology.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s

@[simp]
theorem dolbeaultCup_mk (p q r s : ℕ) (φ : TauCeti.Dolbeault.closedForms E M ℂ p q)
    (ψ : TauCeti.Dolbeault.closedForms E M ℂ r s) :
    dolbeaultCup p q r s (TauCeti.dolbeaultCohomology.mk p q φ)
        (TauCeti.dolbeaultCohomology.mk r s ψ) =
      TauCeti.dolbeaultCohomology.mk (p + r) (q + s)
        (TauCeti.Dolbeault.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ) :=
  TauCeti.dolbeaultCohomology.wedgeWith_mk (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ

/-- Canonical `ℂ`-linear degree-equality transport on Dolbeault cohomology. -/
def dolbeaultCast {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    TauCeti.dolbeaultCohomology E M ℂ p₁ q₁ ≃ₗ[ℂ] TauCeti.dolbeaultCohomology E M ℂ p₂ q₂ := by
  subst hp; subst hq; exact LinearEquiv.refl ℂ _

@[simp]
theorem dolbeaultCast_rfl {p q : ℕ} (a : TauCeti.dolbeaultCohomology E M ℂ p q) :
    dolbeaultCast rfl rfl a = a := by rfl

@[simp]
theorem dolbeaultCast_symm {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    (dolbeaultCast (E := E) (M := M) hp hq).symm = dolbeaultCast hp.symm hq.symm := by
  subst hp; subst hq; rfl

@[simp]
theorem dolbeaultCast_trans {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂) (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃)
    (a : TauCeti.dolbeaultCohomology E M ℂ p₁ q₁) :
    dolbeaultCast hp₂ hq₂ (dolbeaultCast hp₁ hq₁ a) =
      dolbeaultCast (hp₁.trans hp₂) (hq₁.trans hq₂) a := by
  subst hp₁; subst hq₁; subst hp₂; subst hq₂; rfl

private lemma cup_cast_left {p₁ q₁ p₂ q₂ r s : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (a : TauCeti.dolbeaultCohomology E M ℂ p₁ q₁)
    (b : TauCeti.dolbeaultCohomology E M ℂ r s) :
    dolbeaultCup p₂ q₂ r s (dolbeaultCast hp hq a) b =
      dolbeaultCast (by omega) (by omega) (dolbeaultCup p₁ q₁ r s a b) := by
  subst hp; subst hq; rfl

private lemma cup_cast_right {p q r₁ s₁ r₂ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (a : TauCeti.dolbeaultCohomology E M ℂ p q)
    (b : TauCeti.dolbeaultCohomology E M ℂ r₁ s₁) :
    dolbeaultCup p q r₂ s₂ a (dolbeaultCast hr hs b) =
      dolbeaultCast (by omega) (by omega) (dolbeaultCup p q r₁ s₁ a b) := by
  subst hr; subst hs; rfl

private def closedFormsCast {p q p' q' : ℕ} (hp : p = p') (hq : q = q')
    (η : TauCeti.Dolbeault.closedForms E M ℂ p q) :
    TauCeti.Dolbeault.closedForms E M ℂ p' q' :=
  hp ▸ hq ▸ η

private lemma coe_closedFormsCast {p q p' q' : ℕ} (hp : p = p') (hq : q = q')
    (η : TauCeti.Dolbeault.closedForms E M ℂ p q) :
    (closedFormsCast hp hq η).1.1 =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (by omega : p + q = p' + q') η.1.1 := by
  subst hp; subst hq; rfl

private lemma dolbeaultCast_mk {p q p' q' : ℕ} (hp : p = p') (hq : q = q')
    (η : TauCeti.Dolbeault.closedForms E M ℂ p q) :
    dolbeaultCast hp hq (TauCeti.dolbeaultCohomology.mk p q η) =
      TauCeti.dolbeaultCohomology.mk p' q' (closedFormsCast hp hq η) := by
  subst hp; subst hq; rfl

private lemma coe_linearEquiv_cast_apply {a b : ℕ} (h : a = b)
    (η : SmoothForm 𝓘(ℝ, E) M ℂ a) (x : M) (v : Fin b → TangentSpace 𝓘(ℝ, E) x) :
    (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) h η).1 x v =
      η.1 x (v ∘ Fin.cast h) := by
  subst h; rfl

private lemma smooth_wedgeWith_cast_left {a₁ a₂ b : ℕ} (ha : a₁ = a₂)
    (α : SmoothForm 𝓘(ℝ, E) M ℂ a₁) (β : SmoothForm 𝓘(ℝ, E) M ℂ b) :
    SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) ha α) β =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (by omega)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α β) := by
  subst ha; rfl

private lemma smooth_wedgeWith_cast_right {a b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (α : SmoothForm 𝓘(ℝ, E) M ℂ a) (β : SmoothForm 𝓘(ℝ, E) M ℂ b₁) :
    SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        α (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hb β) =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) (by omega)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α β) := by
  subst hb; rfl

/-- Graded commutativity of `dolbeaultCup`. -/
theorem dolbeaultCup_comm (p q r s : ℕ) (a : TauCeti.dolbeaultCohomology E M ℂ p q)
    (b : TauCeti.dolbeaultCohomology E M ℂ r s) :
    dolbeaultCup p q r s a b =
      (-1 : ℂ) ^ ((p + q) * (r + s)) •
        dolbeaultCast (Nat.add_comm r p) (Nat.add_comm s q) (dolbeaultCup r s p q b a) := by
  obtain ⟨φ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective p q a
  obtain ⟨ψ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective r s b
  rw [dolbeaultCup_mk, dolbeaultCup_mk, dolbeaultCast_mk, ← map_smul]
  refine congrArg (TauCeti.dolbeaultCohomology.mk (p + r) (q + s)) (Subtype.ext (Subtype.ext ?_))
  ext x v
  simp only [TauCeti.Dolbeault.closedForms.coe_wedgeWith, coe_wedgeWithType, Submodule.coe_smul,
    coe_closedFormsCast, coe_linearEquiv_cast_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply]
  have hcomm := SmoothForm.wedgeWith_comm
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    (fun z w ↦ mul_comm z w) φ.1.1 ψ.1.1 x (v ∘ Fin.cast (by omega))
  simpa [Complex.real_smul, Function.comp_def] using hcomm

/-- Even-degree factors commute strictly under `dolbeaultCup`. -/
theorem dolbeaultCup_even_comm {p q r s : ℕ} (heven : Even (p + q) ∨ Even (r + s))
    (a : TauCeti.dolbeaultCohomology E M ℂ p q) (b : TauCeti.dolbeaultCohomology E M ℂ r s) :
    dolbeaultCup p q r s a b =
      dolbeaultCast (Nat.add_comm r p) (Nat.add_comm s q) (dolbeaultCup r s p q b a) := by
  rw [dolbeaultCup_comm]
  have hev : Even ((p + q) * (r + s)) :=
    heven.elim (fun h ↦ h.mul_right _) (fun h ↦ h.mul_left _)
  rw [hev.neg_one_pow, one_smul]

/-- Associativity of `dolbeaultCup`. -/
theorem dolbeaultCup_assoc (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ)
    (a : TauCeti.dolbeaultCohomology E M ℂ p₁ q₁)
    (b : TauCeti.dolbeaultCohomology E M ℂ p₂ q₂)
    (c : TauCeti.dolbeaultCohomology E M ℂ p₃ q₃) :
    dolbeaultCup (p₁ + p₂) (q₁ + q₂) p₃ q₃ (dolbeaultCup p₁ q₁ p₂ q₂ a b) c =
      dolbeaultCast (Nat.add_assoc p₁ p₂ p₃).symm (Nat.add_assoc q₁ q₂ q₃).symm
        (dolbeaultCup p₁ q₁ (p₂ + p₃) (q₂ + q₃) a (dolbeaultCup p₂ q₂ p₃ q₃ b c)) := by
  obtain ⟨φ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective p₁ q₁ a
  obtain ⟨ψ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective p₂ q₂ b
  obtain ⟨χ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective p₃ q₃ c
  rw [dolbeaultCup_mk, dolbeaultCup_mk, dolbeaultCup_mk, dolbeaultCup_mk, dolbeaultCast_mk]
  refine congrArg (TauCeti.dolbeaultCohomology.mk _ _) (Subtype.ext (Subtype.ext ?_))
  simp only [TauCeti.Dolbeault.closedForms.coe_wedgeWith, coe_wedgeWithType, coe_closedFormsCast,
    smooth_wedgeWith_cast_left, smooth_wedgeWith_cast_right]
  ext x v
  simp only [coe_linearEquiv_cast_apply]
  have hassoc := SmoothForm.wedgeWith_assoc_apply
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
    (fun z₁ z₂ z₃ ↦ mul_assoc z₁ z₂ z₃) φ.1.1 ψ.1.1 χ.1.1 x (v ∘ Fin.cast (by omega))
  simpa [Function.comp_def] using hassoc

/-- Global Dolbeault Lefschetz map `a ↦ a ⌣ cΩ` from `H^{p, q}` to `H^{n - q, n - p}`. -/
def dolbeaultLefschetzMap {n p q k : ℕ} (hpq : p + q + k = n)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k) :
    TauCeti.dolbeaultCohomology E M ℂ p q →ₗ[ℂ]
      TauCeti.dolbeaultCohomology E M ℂ (n - q) (n - p) :=
  (dolbeaultCast (by omega : p + k = n - q) (by omega : q + k = n - p)).toLinearMap ∘ₗ
    (dolbeaultCup p q k k).flip cΩ

@[simp]
theorem dolbeaultLefschetzMap_apply {n p q k : ℕ} (hpq : p + q + k = n)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    (a : TauCeti.dolbeaultCohomology E M ℂ p q) :
    dolbeaultLefschetzMap hpq cΩ a =
      dolbeaultCast (by omega) (by omega) (dolbeaultCup p q k k a cΩ) := by rfl

/-- Dolbeault primitive subspace `P^{p, q} = { a ∈ H^{p, q} | (a ⌣ cΩ) ⌣ cω = 0 }`. -/
def dolbeaultPrimitiveSubspace {p q k : ℕ}
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1) :
    Submodule ℂ (TauCeti.dolbeaultCohomology E M ℂ p q) :=
  LinearMap.ker (((dolbeaultCup (p + k) (q + k) 1 1).flip cω) ∘ₗ
    ((dolbeaultCup p q k k).flip cΩ))

@[simp]
theorem mem_dolbeaultPrimitiveSubspace_iff {p q k : ℕ}
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    (a : TauCeti.dolbeaultCohomology E M ℂ p q) :
    a ∈ dolbeaultPrimitiveSubspace cΩ cω ↔
      dolbeaultCup (p + k) (q + k) 1 1 (dolbeaultCup p q k k a cΩ) cω = 0 := by rfl

/-- Left cup-product map `η ↦ cω ⌣ η` from `H^{p - 1, q - 1}` to `H^{p, q}` (`1 ≤ p`, `1 ≤ q`). -/
def dolbeaultWedgeLeftMap (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    TauCeti.dolbeaultCohomology E M ℂ (p - 1) (q - 1) →ₗ[ℂ]
      TauCeti.dolbeaultCohomology E M ℂ p q :=
  (dolbeaultCast (by omega : 1 + (p - 1) = p) (by omega : 1 + (q - 1) = q)).toLinearMap ∘ₗ
    dolbeaultCup 1 1 (p - 1) (q - 1) cω

@[simp]
theorem dolbeaultWedgeLeftMap_apply (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (η : TauCeti.dolbeaultCohomology E M ℂ (p - 1) (q - 1)) :
    dolbeaultWedgeLeftMap cω hp hq η =
      dolbeaultCast (by omega) (by omega) (dolbeaultCup 1 1 (p - 1) (q - 1) cω η) := by rfl

/-- Subspace `cω ⌣ H^{p - 1, q - 1} ≤ H^{p, q}` (`⊥` when `p = 0 ∨ q = 0`). -/
def dolbeaultLefschetzConeRange (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    (p q : ℕ) : Submodule ℂ (TauCeti.dolbeaultCohomology E M ℂ p q) :=
  if h : 1 ≤ p ∧ 1 ≤ q then LinearMap.range (dolbeaultWedgeLeftMap cω h.1 h.2) else ⊥

theorem dolbeaultLefschetzConeRange_def (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    (p q : ℕ) :
    dolbeaultLefschetzConeRange cω p q =
      if h : 1 ≤ p ∧ 1 ≤ q then LinearMap.range (dolbeaultWedgeLeftMap cω h.1 h.2)
      else ⊥ := by rfl

/-- Conjugate-linear `ℂ`-semilinear equivalence
`H^{p, q}_{∂bar}(M; ℂ) →ₗ⋆[ℂ] H^{q, p}_{∂bar}(M; ℂ)` on a `∂∂bar`-manifold. -/
def dolbeaultConjSemilinear (p q : ℕ) [TauCeti.IsDdbarManifold E M] :
    TauCeti.dolbeaultCohomology E M ℂ p q →ₗ⋆[ℂ] TauCeti.dolbeaultCohomology E M ℂ q p where
  toFun := TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) p q
  map_add' := (TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) p q).map_add
  map_smul' c x := TauCeti.dolbeaultCohomology.conjEquiv_smul p q c x

@[simp]
theorem dolbeaultConjSemilinear_apply (p q : ℕ) [TauCeti.IsDdbarManifold E M]
    (x : TauCeti.dolbeaultCohomology E M ℂ p q) :
    dolbeaultConjSemilinear p q x =
      TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) p q x := by rfl

section OverflowAndAlgebraicLD

variable [FiniteDimensional ℂ E]

/-- Dolbeault cohomology vanishes whenever `p > finrank ℂ E` or `q > finrank ℂ E`. -/
theorem dolbeaultCohomology_eq_zero_of_gt {n p q : ℕ} (hn : Module.finrank ℂ E = n)
    (hgt : n < p ∨ n < q) (a : TauCeti.dolbeaultCohomology E M ℂ p q) : a = 0 := by
  obtain ⟨φ, rfl⟩ := TauCeti.dolbeaultCohomology.mk_surjective p q a
  have htype : φ.1.1.IsOfType (ofComplexManifold E M) p q :=
    ((ofComplexManifold E M).mem_typeForms p q φ.1.1).mp φ.1.2
  have h0 : φ.1.1 = 0 := by
    rcases hgt with hp | hq
    · exact htype.eq_zero_of_finrank_lt_left (by omega)
    · exact htype.eq_zero_of_finrank_lt_right (by omega)
  have hφ0 : φ = 0 := Subtype.ext (Subtype.ext h0)
  rw [hφ0, map_zero]

/-- **Algebraic Cohomological Lefschetz Decomposition (`LD` from `HLT`)**: if `p + q + k = n` and
multiplication by `cΩ ⌣ (cω ⌣ cω)` is bijective at `(p - 1, q - 1)` whenever `1 ≤ p ∧ 1 ≤ q`, then
`H^{p, q}(M; ℂ) = (cω ⌣ H^{p - 1, q - 1}(M; ℂ)) ⊕ P^{p, q}(M; ℂ)`. -/
theorem dolbeault_isCompl_of_lefschetz {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    (hpq : p + q + k = n)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    (cω : TauCeti.dolbeaultCohomology E M ℂ 1 1)
    (hL1 : ∀ (_ : 1 ≤ p) (_ : 1 ≤ q),
      Function.Bijective (dolbeaultLefschetzMap (by omega : (p - 1) + (q - 1) + (k + 2) = n)
        (dolbeaultCup k k 2 2 cΩ (dolbeaultCup 1 1 1 1 cω cω)))) :
    IsCompl (dolbeaultLefschetzConeRange cω p q) (dolbeaultPrimitiveSubspace cΩ cω) := by
  by_cases h1 : 1 ≤ p ∧ 1 ≤ q
  · have hbij := hL1 h1.1 h1.2
    let j := dolbeaultWedgeLeftMap cω h1.1 h1.2
    let Φ : TauCeti.dolbeaultCohomology E M ℂ p q →ₗ[ℂ]
        TauCeti.dolbeaultCohomology E M ℂ (n - (q - 1)) (n - (p - 1)) :=
      (dolbeaultCast (by omega : (p + k) + 1 = n - (q - 1))
        (by omega : (q + k) + 1 = n - (p - 1))).toLinearMap ∘ₗ
        (((dolbeaultCup (p + k) (q + k) 1 1).flip cω) ∘ₗ ((dolbeaultCup p q k k).flip cΩ))
    have hcomp_eq : Φ ∘ₗ j =
        dolbeaultLefschetzMap (by omega : (p - 1) + (q - 1) + (k + 2) = n)
          (dolbeaultCup k k 2 2 cΩ (dolbeaultCup 1 1 1 1 cω cω)) := by
      ext η
      simp only [LinearMap.comp_apply, Φ, j, dolbeaultWedgeLeftMap_apply, LinearEquiv.coe_coe,
        LinearMap.flip_apply, dolbeaultLefschetzMap_apply]
      have hcomm1 : dolbeaultCup 1 1 (p - 1) (q - 1) cω η =
          dolbeaultCast (by omega) (by omega) (dolbeaultCup (p - 1) (q - 1) 1 1 η cω) :=
        dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω η
      rw [hcomm1, dolbeaultCast_trans, cup_cast_left, cup_cast_left, dolbeaultCast_trans]
      have hassoc1 := dolbeaultCup_assoc (p - 1) (q - 1) 1 1 k k η cω cΩ
      rw [hassoc1, cup_cast_left, dolbeaultCast_trans]
      have hcomm2 : dolbeaultCup 1 1 k k cω cΩ =
          dolbeaultCast (by omega) (by omega) (dolbeaultCup k k 1 1 cΩ cω) :=
        dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω cΩ
      rw [hcomm2, cup_cast_right, cup_cast_left, dolbeaultCast_trans]
      have hassoc2 := dolbeaultCup_assoc (p - 1) (q - 1) (k + 1) (k + 1) 1 1 η
        (dolbeaultCup k k 1 1 cΩ cω) cω
      rw [hassoc2, dolbeaultCast_trans]
      have hassoc3 := dolbeaultCup_assoc k k 1 1 1 1 cΩ cω cω
      rw [hassoc3, cup_cast_right, dolbeaultCast_trans]
    let e := LinearEquiv.ofBijective (Φ ∘ₗ j) (hcomp_eq.symm ▸ hbij)
    have hU : dolbeaultLefschetzConeRange cω p q = LinearMap.range j := by
      simp [dolbeaultLefschetzConeRange_def, h1, j]
    have hP : dolbeaultPrimitiveSubspace cΩ cω = LinearMap.ker Φ := by
      ext a
      simp only [mem_dolbeaultPrimitiveSubspace_iff, LinearMap.mem_ker, Φ, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.flip_apply, EmbeddingLike.map_eq_zero_iff]
    rw [hU, hP]
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro _ ⟨η, rfl⟩ hker
      have he : e η = 0 := hker
      rw [e.map_eq_zero_iff.mp he, map_zero]
    · rw [Submodule.eq_top_iff']
      intro x
      let η := e.symm (Φ x)
      refine Submodule.mem_sup.mpr ⟨j η, ⟨η, rfl⟩, x - j η, ?_, add_sub_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub]
      have hΦj : Φ (j η) = Φ x := e.apply_symm_apply (Φ x)
      rw [hΦj, sub_self]
  · have hU : dolbeaultLefschetzConeRange cω p q = ⊥ := by
      simp [dolbeaultLefschetzConeRange_def, h1]
    have hP : dolbeaultPrimitiveSubspace (p := p) (q := q) cΩ cω = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro a
      rw [mem_dolbeaultPrimitiveSubspace_iff]
      exact dolbeaultCohomology_eq_zero_of_gt hn (by omega) _
    rw [hU, hP]
    exact isCompl_bot_top

end OverflowAndAlgebraicLD

section HermitianPairing

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

/-- **Global Hermitian Hodge–Riemann intersection pairing** on `H^{p, q}_{∂bar}(M; ℂ)`:
`Q_{cΩ}(a, b) = i^{p - q} (-1)^{(p + q)(p + q - 1)/2} ∫_M (a ⌣ b̄) ⌣ cΩ`. -/
def dolbeaultHodgeRiemannPairing {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k) :
    TauCeti.dolbeaultCohomology E M ℂ p q →ₗ[ℂ]
      TauCeti.dolbeaultCohomology E M ℂ p q →ₗ⋆[ℂ] ℂ where
  toFun a :=
    { toFun := fun b ↦
        Complex.I ^ ((p : ℤ) - q) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) *
          dolbeaultTopIntegral hn
            (dolbeaultCast (by omega : (p + q) + k = n) (by omega : (q + p) + k = n)
              (dolbeaultCup (p + q) (q + p) k k
                (dolbeaultCup p q q p a (dolbeaultConjSemilinear p q b)) cΩ))
      map_add' := fun b₁ b₂ ↦ by simp [map_add, mul_add]
      map_smul' := fun c b ↦ by
        simp only [dolbeaultConjSemilinear_apply, TauCeti.dolbeaultCohomology.conjEquiv_smul,
          map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  map_add' a₁ a₂ := by ext b; simp [map_add, mul_add]
  map_smul' c a := by ext b; simp [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem dolbeaultHodgeRiemannPairing_apply {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    (a b : TauCeti.dolbeaultCohomology E M ℂ p q) :
    dolbeaultHodgeRiemannPairing hn hpq cΩ a b =
      Complex.I ^ ((p : ℤ) - q) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) *
        dolbeaultTopIntegral hn
          (dolbeaultCast (by omega) (by omega)
            (dolbeaultCup (p + q) (q + p) k k
              (dolbeaultCup p q q p a
                (TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) p q b)) cΩ)) := by rfl

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma mapCoeff_conj_wedgeWith_aux {m₁ m₂ : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℂ m₁) (β : SmoothForm 𝓘(ℝ, E) M ℂ m₂) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α β) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) := by
  ext z w
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.wedgeWith_apply]
  change conj ((((m₁.factorial : ℝ) * (m₂.factorial : ℝ))⁻¹) • _) = _
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.real_smul]
  congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]; congr 1
  exact map_mul (starRingEnd ℂ) _ _

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma typeForms_conj_wedge_eq (p q r s : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) r s) :
    conjTypeEquiv (p + r) (q + s)
        ((ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) p q r s α β) =
      (ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) q p s r
        (conjTypeEquiv p q α) (conjTypeEquiv r s β) := by
  apply Subtype.ext
  rw [coe_conjTypeEquiv, coe_wedgeWithType, SmoothForm.mapCoeff_cast, SmoothForm.cast_cast,
    mapCoeff_conj_wedgeWith_aux, coe_wedgeWithType, coe_conjTypeEquiv, coe_conjTypeEquiv,
    smooth_wedgeWith_cast_left, smooth_wedgeWith_cast_right, SmoothForm.cast_cast,
    SmoothForm.cast_cast]

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private def bcToDolbeaultClosed (p q : ℕ) :
    TauCeti.BottChern.closedForms E M ℂ p q →ₗ[ℂ] TauCeti.Dolbeault.closedForms E M ℂ p q :=
  Submodule.inclusion (R := ℂ)
    (TauCeti.BottChern.closedForms_le_dolbeaultClosedForms (E := E) (M := M) (F := ℂ) p q)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma toDolbeault_mk_bc (p q : ℕ) (φ : TauCeti.BottChern.closedForms E M ℂ p q) :
    TauCeti.bottChernCohomology.toDolbeault (E := E) (M := M) (F := ℂ) p q
        (TauCeti.bottChernCohomology.mk p q φ) =
      TauCeti.dolbeaultCohomology.mk p q (bcToDolbeaultClosed p q φ) :=
  TauCeti.bottChernCohomology.toDolbeault_mk p q φ

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma closedForms_conj_wedge_eq (p q r s : ℕ)
    (φ : TauCeti.BottChern.closedForms E M ℂ p q)
    (ψ : TauCeti.BottChern.closedForms E M ℂ r s) :
    bcToDolbeaultClosed (q + s) (p + r)
        (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) (p + r) (q + s)
          (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ)) =
      TauCeti.Dolbeault.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) q p s r
        (bcToDolbeaultClosed q p (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) p q φ))
        (bcToDolbeaultClosed s r
          (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) r s ψ)) := by
  let φ' : TauCeti.Dolbeault.closedForms E M ℂ q p :=
    bcToDolbeaultClosed q p (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) p q φ)
  let ψ' : TauCeti.Dolbeault.closedForms E M ℂ s r :=
    bcToDolbeaultClosed s r (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) r s ψ)
  let ω' : TauCeti.Dolbeault.closedForms E M ℂ (q + s) (p + r) :=
    bcToDolbeaultClosed (q + s) (p + r)
      (TauCeti.BottChern.closedFormsConjEquiv (E := E) (M := M) (p + r) (q + s)
        (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ))
  change ω' = TauCeti.Dolbeault.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) q p s r φ' ψ'
  apply Subtype.ext
  have hω : ω'.1 = conjTypeEquiv (p + r) (q + s)
      ((ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) p q r s φ.1 ψ.1) :=
    (TauCeti.BottChern.coe_closedFormsConjEquiv (p + r) (q + s) _).trans
      (congrArg (conjTypeEquiv (p + r) (q + s))
        (TauCeti.BottChern.closedForms.coe_wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ))
  have hφ : φ'.1 = conjTypeEquiv p q φ.1 := TauCeti.BottChern.coe_closedFormsConjEquiv p q φ
  have hψ : ψ'.1 = conjTypeEquiv r s ψ.1 := TauCeti.BottChern.coe_closedFormsConjEquiv r s ψ
  have hrhs : (TauCeti.Dolbeault.closedForms.wedgeWith
      (ContinuousLinearMap.mul ℂ ℂ) q p s r φ' ψ').1 =
      (ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) q p s r
        (conjTypeEquiv p q φ.1) (conjTypeEquiv r s ψ.1) :=
    (TauCeti.Dolbeault.closedForms.coe_wedgeWith (ContinuousLinearMap.mul ℂ ℂ) q p s r φ' ψ').trans
      (congrArg₂ (fun u v ↦
        (ofComplexManifold E M).wedgeWithType (ContinuousLinearMap.mul ℂ ℂ) q p s r u v) hφ hψ)
  exact hω.trans ((typeForms_conj_wedge_eq p q r s φ.1 ψ.1).trans hrhs.symm)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma exists_toDolbeault_mk_eq (p q : ℕ) [TauCeti.IsDdbarManifold E M]
    (a : TauCeti.dolbeaultCohomology E M ℂ p q) :
    ∃ φ : TauCeti.BottChern.closedForms E M ℂ p q,
      TauCeti.bottChernCohomology.toDolbeault p q (TauCeti.bottChernCohomology.mk p q φ) = a := by
  obtain ⟨x, rfl⟩ := (TauCeti.bottChernCohomology.equivDolbeault (E := E) (M := M) p q).surjective a
  obtain ⟨φ, rfl⟩ := TauCeti.bottChernCohomology.mk_surjective p q x
  exact ⟨φ, (TauCeti.bottChernCohomology.equivDolbeault_apply p q _).symm⟩

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma conjEquiv_cup (p q r s : ℕ) [TauCeti.IsDdbarManifold E M]
    (a : TauCeti.dolbeaultCohomology E M ℂ p q)
    (b : TauCeti.dolbeaultCohomology E M ℂ r s) :
    TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) (p + r) (q + s)
        (dolbeaultCup p q r s a b) =
      dolbeaultCup q p s r
        (TauCeti.dolbeaultCohomology.conjEquiv p q a)
        (TauCeti.dolbeaultCohomology.conjEquiv r s b) := by
  obtain ⟨φ, rfl⟩ := exists_toDolbeault_mk_eq p q a
  obtain ⟨ψ, rfl⟩ := exists_toDolbeault_mk_eq r s b
  have hbc : TauCeti.Dolbeault.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s
      (bcToDolbeaultClosed p q φ) (bcToDolbeaultClosed r s ψ) =
      bcToDolbeaultClosed (p + r) (q + s)
        (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ) :=
    Subtype.ext
      ((TauCeti.Dolbeault.closedForms.coe_wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s
        (bcToDolbeaultClosed p q φ) (bcToDolbeaultClosed r s ψ)).trans
        (TauCeti.BottChern.closedForms.coe_wedgeWith
          (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ).symm)
  have hl1 : dolbeaultCup p q r s
      (TauCeti.bottChernCohomology.toDolbeault p q (TauCeti.bottChernCohomology.mk p q φ))
      (TauCeti.bottChernCohomology.toDolbeault r s (TauCeti.bottChernCohomology.mk r s ψ)) =
      TauCeti.bottChernCohomology.toDolbeault (p + r) (q + s)
        (TauCeti.bottChernCohomology.mk (p + r) (q + s)
          (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s φ ψ)) :=
    (congrArg₂ (fun u v ↦ dolbeaultCup p q r s u v)
      (toDolbeault_mk_bc p q φ) (toDolbeault_mk_bc r s ψ)).trans
      ((dolbeaultCup_mk p q r s _ _).trans
        ((congrArg (TauCeti.dolbeaultCohomology.mk (p + r) (q + s)) hbc).trans
          (toDolbeault_mk_bc (p + r) (q + s) _).symm))
  have hr1 : TauCeti.dolbeaultCohomology.conjEquiv p q
      (TauCeti.bottChernCohomology.toDolbeault p q (TauCeti.bottChernCohomology.mk p q φ)) =
      TauCeti.dolbeaultCohomology.mk q p
        (bcToDolbeaultClosed q p (TauCeti.BottChern.closedFormsConjEquiv p q φ)) :=
    (TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault p q _).trans
      ((congrArg (TauCeti.bottChernCohomology.toDolbeault q p)
        (TauCeti.bottChernCohomology.conjEquiv_mk p q φ)).trans (toDolbeault_mk_bc q p _))
  have hr2 : TauCeti.dolbeaultCohomology.conjEquiv r s
      (TauCeti.bottChernCohomology.toDolbeault r s (TauCeti.bottChernCohomology.mk r s ψ)) =
      TauCeti.dolbeaultCohomology.mk s r
        (bcToDolbeaultClosed s r (TauCeti.BottChern.closedFormsConjEquiv r s ψ)) :=
    (TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault r s _).trans
      ((congrArg (TauCeti.bottChernCohomology.toDolbeault s r)
        (TauCeti.bottChernCohomology.conjEquiv_mk r s ψ)).trans (toDolbeault_mk_bc s r _))
  exact (congrArg (TauCeti.dolbeaultCohomology.conjEquiv (p + r) (q + s)) hl1).trans
    ((TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault (p + r) (q + s) _).trans
      ((congrArg (TauCeti.bottChernCohomology.toDolbeault (q + s) (p + r))
          (TauCeti.bottChernCohomology.conjEquiv_mk (p + r) (q + s) _)).trans
        ((toDolbeault_mk_bc (q + s) (p + r) _).trans
          ((congrArg (TauCeti.dolbeaultCohomology.mk (q + s) (p + r))
              (closedForms_conj_wedge_eq p q r s φ ψ)).trans
            ((dolbeaultCup_mk q p s r _ _).symm.trans
              (congrArg₂ (fun u v ↦ dolbeaultCup q p s r u v) hr1.symm hr2.symm))))))

private lemma dolbeaultTopIntegral_conjEquiv {n : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (x : TauCeti.dolbeaultCohomology E M ℂ n n) :
    dolbeaultTopIntegral hn (TauCeti.dolbeaultCohomology.conjEquiv n n x) =
      conj (dolbeaultTopIntegral hn x) := by
  obtain ⟨y, rfl⟩ := (TauCeti.bottChernCohomology.equivDolbeault (E := E) (M := M) n n).surjective x
  obtain ⟨φ, rfl⟩ := TauCeti.bottChernCohomology.mk_surjective n n y
  rw [TauCeti.bottChernCohomology.equivDolbeault_apply,
    TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault, TauCeti.bottChernCohomology.conjEquiv_mk,
    TauCeti.bottChernCohomology.toDolbeault_mk, TauCeti.bottChernCohomology.toDolbeault_mk,
    dolbeaultTopIntegral_mk, dolbeaultTopIntegral_mk]
  simp only [Submodule.coe_inclusion, TauCeti.BottChern.coe_closedFormsConjEquiv, coe_conjTypeEquiv,
    SmoothForm.cast_cast]
  have hcast_map : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
      (by omega : n + n = 2 * n) (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1.1) =
      SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
          (by omega : n + n = 2 * n) φ.1.1) := by
    have h : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a),
        LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab
          (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η) =
          SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hab η) := by
      rintro a _ rfl _; rfl
    exact h _ _ _ _
  rw [hcast_map, integralComplexTopForm_conj]

/-- **Hermitian symmetry** of `dolbeaultHodgeRiemannPairing` for conjugation-invariant `cΩ`. -/
theorem dolbeaultHodgeRiemannPairing_conj_symm {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    {cΩ : TauCeti.dolbeaultCohomology E M ℂ k k}
    (hcΩ : TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) k k cΩ = cΩ)
    (a b : TauCeti.dolbeaultCohomology E M ℂ p q) :
    dolbeaultHodgeRiemannPairing hn hpq cΩ a b =
      conj (dolbeaultHodgeRiemannPairing hn hpq cΩ b a) := by
  rw [dolbeaultHodgeRiemannPairing_apply, dolbeaultHodgeRiemannPairing_apply, map_mul, map_mul,
    ← dolbeaultTopIntegral_conjEquiv hn]
  have hcast_conj : ∀ (r s : ℕ) (hr : r = n) (hs : s = n)
      (u : TauCeti.dolbeaultCohomology E M ℂ r s),
      TauCeti.dolbeaultCohomology.conjEquiv n n (dolbeaultCast hr hs u) =
        dolbeaultCast hs hr (TauCeti.dolbeaultCohomology.conjEquiv r s u) := by
    rintro _ _ rfl rfl _; rfl
  rw [hcast_conj, conjEquiv_cup, conjEquiv_cup, TauCeti.dolbeaultCohomology.conjEquiv_conjEquiv,
    hcΩ]
  have hcomm := dolbeaultCup_comm q p p q
    (TauCeti.dolbeaultCohomology.conjEquiv p q b) a
  have hsign_eq : (-1 : ℂ) ^ ((q + p) * (p + q)) = (-1 : ℂ) ^ (p + q) := by
    rw [Nat.add_comm q p]
    rcases Nat.even_or_odd (p + q) with h | h
    · rw [(h.mul_left _).neg_one_pow, h.neg_one_pow]
    · rw [(h.mul h).neg_one_pow, h.neg_one_pow]
  rw [hcomm, hsign_eq, LinearMap.map_smul₂, map_smul, map_smul, cup_cast_left,
    dolbeaultCast_trans]
  have hnegI : conj (Complex.I ^ ((p : ℤ) - q)) =
      (-1 : ℂ) ^ (p + q) * Complex.I ^ ((p : ℤ) - q) := by
    rw [map_zpow₀, Complex.conj_I, show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_zpow]
    congr 1
    have hdiff : ((p : ℤ) - q) = (p + q : ℤ) + (-2 * (q : ℤ)) := by ring
    rw [hdiff, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
      show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, _root_.one_zpow, mul_one, ← Int.natCast_add,
      zpow_natCast]
  have hpow_real : conj ((-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2)) =
      (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) := by simp
  have hsq : (-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hnegI, hpow_real, smul_eq_mul]
  calc Complex.I ^ ((p : ℤ) - q) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * _
      = ((-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q)) *
          (Complex.I ^ ((p : ℤ) - q) * (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) * _) := by
          rw [hsq, one_mul]
    _ = _ := by ring

/-- Self-pairings under `dolbeaultHodgeRiemannPairing` are real when `cΩ` is real. -/
theorem dolbeaultHodgeRiemannPairing_self_im {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    {cΩ : TauCeti.dolbeaultCohomology E M ℂ k k}
    (hcΩ : TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) k k cΩ = cΩ)
    (a : TauCeti.dolbeaultCohomology E M ℂ p q) :
    (dolbeaultHodgeRiemannPairing hn hpq cΩ a a).im = 0 :=
  Complex.conj_eq_iff_im.mp (dolbeaultHodgeRiemannPairing_conj_symm hn hpq hcΩ a a).symm

/-- **`Q_{cΩ}`-orthogonality** of `cω ⌣ H^{p - 1, q - 1}` and `P^{p, q}` for real `cΩ` and `cω`. -/
theorem dolbeaultHodgeRiemannPairing_cone_primitive_eq_zero {n p q k : ℕ}
    (hn : Module.finrank ℂ E = n) [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    {cΩ : TauCeti.dolbeaultCohomology E M ℂ k k}
    {cω : TauCeti.dolbeaultCohomology E M ℂ 1 1}
    (hcΩ : TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) k k cΩ = cΩ)
    (hcω : TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) 1 1 cω = cω)
    {a b : TauCeti.dolbeaultCohomology E M ℂ p q}
    (ha : a ∈ dolbeaultLefschetzConeRange cω p q)
    (hb : b ∈ dolbeaultPrimitiveSubspace cΩ cω) :
    dolbeaultHodgeRiemannPairing hn hpq cΩ a b = 0 := by
  by_cases h1 : 1 ≤ p ∧ 1 ≤ q
  · rw [dolbeaultLefschetzConeRange_def] at ha; split_ifs at ha
    obtain ⟨η, rfl⟩ := LinearMap.mem_range.mp ha
    rw [mem_dolbeaultPrimitiveSubspace_iff] at hb
    have hb_bar : dolbeaultCup (q + k) (p + k) 1 1
        (dolbeaultCup q p k k (TauCeti.dolbeaultCohomology.conjEquiv p q b) cΩ) cω = 0 := by
      have hc := congrArg (TauCeti.dolbeaultCohomology.conjEquiv ((p + k) + 1) ((q + k) + 1)) hb
      rwa [map_zero, conjEquiv_cup, conjEquiv_cup, hcΩ, hcω] at hc
    rw [dolbeaultHodgeRiemannPairing_apply, dolbeaultWedgeLeftMap_apply]
    suffices hcup0 : dolbeaultCup (p + q) (q + p) k k
        (dolbeaultCup p q q p (dolbeaultCast (by omega : 1 + (p - 1) = p)
          (by omega : 1 + (q - 1) = q) (dolbeaultCup 1 1 (p - 1) (q - 1) cω η))
          (TauCeti.dolbeaultCohomology.conjEquiv p q b)) cΩ = 0 by
      rw [hcup0, map_zero, map_zero, mul_zero]
    rw [cup_cast_left, cup_cast_left, dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω η,
      cup_cast_left, cup_cast_left, dolbeaultCast_trans]
    set b' := TauCeti.dolbeaultCohomology.conjEquiv p q b
    rw [dolbeaultCup_assoc (p - 1) (q - 1) 1 1 q p η cω b', cup_cast_left, dolbeaultCast_trans,
      dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω b', cup_cast_right, cup_cast_left,
      dolbeaultCast_trans, dolbeaultCup_assoc (p - 1) (q - 1) (q + 1) (p + 1) k k η _ cΩ,
      dolbeaultCast_trans, dolbeaultCup_assoc q p 1 1 k k b' cω cΩ, cup_cast_right,
      dolbeaultCast_trans, dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω cΩ, cup_cast_right,
      cup_cast_right, dolbeaultCast_trans]
    have hzero_rhs : dolbeaultCast (Nat.add_assoc q k 1).symm (Nat.add_assoc p k 1).symm
        (dolbeaultCup q p (k + 1) (k + 1) b' (dolbeaultCup k k 1 1 cΩ cω)) = 0 := by
      rw [(dolbeaultCup_assoc q p k k 1 1 b' cΩ cω).symm, hb_bar]
    rw [(dolbeaultCast _ _).injective (hzero_rhs.trans (map_zero _).symm), map_zero, map_zero]
  · rw [dolbeaultLefschetzConeRange_def] at ha; split_ifs at ha
    rw [Submodule.mem_bot] at ha; rw [ha, map_zero, LinearMap.zero_apply]

/-- Sign-flip identity under `cω ⌣ ·`:
`Q_{cΩ}(cω ⌣ η₁, cω ⌣ η₂) = - Q_{cΩ ⌣ cω^2}(η₁, η₂)` for real `(1, 1)`-class `cω`. -/
theorem dolbeaultHodgeRiemannPairing_wedgeLeft {n p q k : ℕ} (hn : Module.finrank ℂ E = n)
    [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (cΩ : TauCeti.dolbeaultCohomology E M ℂ k k)
    {cω : TauCeti.dolbeaultCohomology E M ℂ 1 1}
    (hcω : TauCeti.dolbeaultCohomology.conjEquiv (E := E) (M := M) 1 1 cω = cω)
    (η₁ η₂ : TauCeti.dolbeaultCohomology E M ℂ (p - 1) (q - 1)) :
    dolbeaultHodgeRiemannPairing hn hpq cΩ
        (dolbeaultWedgeLeftMap cω hp hq η₁) (dolbeaultWedgeLeftMap cω hp hq η₂) =
      -dolbeaultHodgeRiemannPairing hn (by omega : (p - 1) + (q - 1) + (k + 2) = n)
        (dolbeaultCup k k 2 2 cΩ (dolbeaultCup 1 1 1 1 cω cω)) η₁ η₂ := by
  have hI_exp : (p : ℤ) - q = ((p - 1 : ℕ) : ℤ) - ((q - 1 : ℕ) : ℤ) := by omega
  have hsign : (-1 : ℂ) ^ ((p + q) * (p + q - 1) / 2) =
      -((-1 : ℂ) ^ ((p - 1 + (q - 1)) * (p - 1 + (q - 1) - 1) / 2)) := by
    set m := p - 1 + (q - 1)
    have hsum : p + q = m + 2 := by omega
    rw [hsum]
    have hdiv : (m + 2) * (m + 2 - 1) / 2 = m * (m - 1) / 2 + (2 * m + 1) := by
      cases m with
      | zero => simp
      | succ m' =>
        have h1 : (m' + 1 + 2) * (m' + 1 + 2 - 1) =
            (m' + 1) * m' + 2 * (2 * (m' + 1) + 1) := by
          have hs : m' + 1 + 2 - 1 = m' + 2 := by omega
          rw [hs]; ring
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]; simp
    rw [hdiv, pow_add, pow_add, pow_mul]; norm_num
  rw [dolbeaultHodgeRiemannPairing_apply, dolbeaultHodgeRiemannPairing_apply, hI_exp, hsign]
  suffices htop : dolbeaultCast (by omega : (p + q) + k = n) (by omega : (q + p) + k = n)
      (dolbeaultCup (p + q) (q + p) k k
        (dolbeaultCup p q q p (dolbeaultWedgeLeftMap cω hp hq η₁)
          (TauCeti.dolbeaultCohomology.conjEquiv p q (dolbeaultWedgeLeftMap cω hp hq η₂))) cΩ) =
      dolbeaultCast (by omega : ((p - 1) + (q - 1)) + (k + 2) = n)
        (by omega : ((q - 1) + (p - 1)) + (k + 2) = n)
        (dolbeaultCup ((p - 1) + (q - 1)) ((q - 1) + (p - 1)) (k + 2) (k + 2)
          (dolbeaultCup (p - 1) (q - 1) (q - 1) (p - 1) η₁
            (TauCeti.dolbeaultCohomology.conjEquiv (p - 1) (q - 1) η₂))
          (dolbeaultCup k k 2 2 cΩ (dolbeaultCup 1 1 1 1 cω cω))) by
    rw [htop]; ring
  have hconj_w : TauCeti.dolbeaultCohomology.conjEquiv p q (dolbeaultWedgeLeftMap cω hp hq η₂) =
      dolbeaultCast (by omega : 1 + (q - 1) = q) (by omega : 1 + (p - 1) = p)
        (dolbeaultCup 1 1 (q - 1) (p - 1) cω
          (TauCeti.dolbeaultCohomology.conjEquiv (p - 1) (q - 1) η₂)) := by
    have hcast_c : ∀ (r s : ℕ) (hr : r = p) (hs : s = q)
        (u : TauCeti.dolbeaultCohomology E M ℂ r s),
        TauCeti.dolbeaultCohomology.conjEquiv p q (dolbeaultCast hr hs u) =
          dolbeaultCast hs hr (TauCeti.dolbeaultCohomology.conjEquiv r s u) := by
      rintro _ _ rfl rfl _; rfl
    rw [dolbeaultWedgeLeftMap_apply, hcast_c, conjEquiv_cup, hcω]
  rw [hconj_w, dolbeaultWedgeLeftMap_apply, cup_cast_left, cup_cast_right, dolbeaultCast_trans,
    cup_cast_left, dolbeaultCast_trans]
  set ξ₂ := TauCeti.dolbeaultCohomology.conjEquiv (p - 1) (q - 1) η₂
  have hc1 : dolbeaultCup 1 1 (p - 1) (q - 1) cω η₁ =
      dolbeaultCast (by omega) (by omega) (dolbeaultCup (p - 1) (q - 1) 1 1 η₁ cω) :=
    dolbeaultCup_even_comm (Or.inl ⟨1, rfl⟩) cω η₁
  rw [hc1, cup_cast_left, cup_cast_left, dolbeaultCast_trans]
  have ha1 := dolbeaultCup_assoc (p - 1) (q - 1) 1 1 (1 + (q - 1)) (1 + (p - 1)) η₁ cω
    (dolbeaultCup 1 1 (q - 1) (p - 1) cω ξ₂)
  rw [ha1, cup_cast_left, dolbeaultCast_trans]
  have hc_cω2 : dolbeaultCup 1 1 (1 + (q - 1)) (1 + (p - 1)) cω
      (dolbeaultCup 1 1 (q - 1) (p - 1) cω ξ₂) =
      dolbeaultCast (by omega) (by omega)
        (dolbeaultCup (q - 1) (p - 1) 2 2 ξ₂ (dolbeaultCup 1 1 1 1 cω cω)) := by
    have ha2 := dolbeaultCup_assoc 1 1 1 1 (q - 1) (p - 1) cω cω ξ₂
    have ha2' : dolbeaultCup 1 1 (1 + (q - 1)) (1 + (p - 1)) cω
        (dolbeaultCup 1 1 (q - 1) (p - 1) cω ξ₂) =
        dolbeaultCast (Nat.add_assoc 1 1 (q - 1)) (Nat.add_assoc 1 1 (p - 1))
          (dolbeaultCup 2 2 (q - 1) (p - 1) (dolbeaultCup 1 1 1 1 cω cω) ξ₂) := by
      have h := congrArg (dolbeaultCast (Nat.add_assoc 1 1 (q - 1)) (Nat.add_assoc 1 1 (p - 1)))
        ha2
      simpa using h.symm
    have hcomm_2 := dolbeaultCup_even_comm (Or.inl ⟨2, rfl⟩) (dolbeaultCup 1 1 1 1 cω cω) ξ₂
    rw [ha2', hcomm_2, dolbeaultCast_trans]
  rw [hc_cω2, cup_cast_right, cup_cast_left, dolbeaultCast_trans]
  have hmid : dolbeaultCup (p - 1) (q - 1) (q - 1 + 2) (p - 1 + 2) η₁
      (dolbeaultCup (q - 1) (p - 1) 2 2 ξ₂ (dolbeaultCup 1 1 1 1 cω cω)) =
      dolbeaultCast (Nat.add_assoc (p - 1) (q - 1) 2) (Nat.add_assoc (q - 1) (p - 1) 2)
        (dolbeaultCup (p - 1 + (q - 1)) (q - 1 + (p - 1)) 2 2
          (dolbeaultCup (p - 1) (q - 1) (q - 1) (p - 1) η₁ ξ₂)
          (dolbeaultCup 1 1 1 1 cω cω)) := by
    have ha3 := dolbeaultCup_assoc (p - 1) (q - 1) (q - 1) (p - 1) 2 2 η₁ ξ₂
      (dolbeaultCup 1 1 1 1 cω cω)
    have h := congrArg
      (dolbeaultCast (Nat.add_assoc (p - 1) (q - 1) 2) (Nat.add_assoc (q - 1) (p - 1) 2)) ha3
    simpa using h.symm
  rw [hmid, cup_cast_left, dolbeaultCast_trans]
  have ha4 := dolbeaultCup_assoc (p - 1 + (q - 1)) (q - 1 + (p - 1)) 2 2 k k
    (dolbeaultCup (p - 1) (q - 1) (q - 1) (p - 1) η₁ ξ₂) (dolbeaultCup 1 1 1 1 cω cω) cΩ
  rw [ha4, dolbeaultCast_trans]
  have hc_end := dolbeaultCup_even_comm (Or.inl ⟨2, rfl⟩) (dolbeaultCup 1 1 1 1 cω cω) cΩ
  rw [hc_end, cup_cast_right, dolbeaultCast_trans]

end HermitianPairing

end DolbeaultCupAndPairing

/-! ### 4. Kähler Classes, Pointwise Positivity Bridge, and Unconditional `(0, 0)` Base Cases -/

section KahlerBridgeAndWitnesses

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma mapCoeff_conj_ofReal_aux {m : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ m) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (SmoothForm.mapCoeff Complex.ofRealCLM α) =
      SmoothForm.mapCoeff Complex.ofRealCLM α := by
  ext x v
  simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- Complexification of a Kähler form `σ` as a `d`-closed Bott–Chern `(1, 1)`-cocycle. -/
def kahlerBottChernForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    TauCeti.BottChern.closedForms E M ℂ 1 1 :=
  ⟨⟨SmoothForm.mapCoeff Complex.ofRealCLM σ, ((ofComplexManifold E M).mem_typeForms 1 1 _).mpr
      ((SmoothTwoForm.invariant_iff_isOfType_one_one σ (ofComplexManifold E M)).mp
        hσ.invariant)⟩, by
    rw [TauCeti.BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mapCoeff,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mp hσ.isClosed, map_zero]⟩

@[simp]
theorem coe_kahlerBottChernForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    (kahlerBottChernForm hσ).1.1 = SmoothForm.mapCoeff Complex.ofRealCLM σ := by rfl

/-- Dolbeault `(1, 1)`-class `{σ}` of a Kähler form `σ`. -/
def kahlerDolbeaultClass {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    TauCeti.dolbeaultCohomology E M ℂ 1 1 :=
  TauCeti.bottChernCohomology.toDolbeault 1 1
    (TauCeti.bottChernCohomology.mk 1 1 (kahlerBottChernForm hσ))

theorem kahlerDolbeaultClass_def {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    kahlerDolbeaultClass hσ = TauCeti.bottChernCohomology.toDolbeault 1 1
      (TauCeti.bottChernCohomology.mk 1 1 (kahlerBottChernForm hσ)) := by rfl

/-- Ordered wedge product `τ_0 ∧ ⋯ ∧ τ_{k-1}` of `k` Kähler forms as a `d`-closed Bott–Chern
`(k, k)`-cocycle. -/
def kahlerWedgeBottChernForm {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) : TauCeti.BottChern.closedForms E M ℂ k k :=
  ⟨⟨LinearEquiv.cast (R := ℝ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) (by omega : 2 * k = k + k)
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd τ)),
      ((ofComplexManifold E M).mem_typeForms k k _).mpr
        ((SmoothTwoForm.wedgeProd_isOfType fun i ↦ (hτ i).invariant).cast
          (by omega : 2 * k = k + k))⟩, by
    rw [TauCeti.BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero]
    have hd : TauCeti.mextDerivₗ 𝓘(ℝ, E) (2 * k) (SmoothTwoForm.wedgeProd τ) = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero (SmoothTwoForm.wedgeProd τ)).mp
        (SmoothTwoForm.wedgeProd_isClosed fun i ↦ (hτ i).isClosed)
    have hcast_d : ∀ (a b : ℕ) (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a),
        TauCeti.mextDerivₗ 𝓘(ℝ, E) a η = 0 → TauCeti.mextDerivₗ 𝓘(ℝ, E) b
          (LinearEquiv.cast (R := ℝ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) hab η) = 0 := by
      rintro a _ rfl η h0; exact h0
    exact hcast_d (2 * k) (k + k) (by omega) _
      (by rw [SmoothForm.mextDerivₗ_mapCoeff, hd, map_zero])⟩

@[simp]
theorem coe_kahlerWedgeBottChernForm {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) :
    (kahlerWedgeBottChernForm hτ).1.1 =
      LinearEquiv.cast (R := ℝ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) (by omega : 2 * k = k + k)
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd τ)) := by rfl

/-- Dolbeault `(k, k)`-class `{τ_0 ∧ ⋯ ∧ τ_{k-1}}` of a wedge product of `k` Kähler forms. -/
def kahlerWedgeDolbeaultClass {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) : TauCeti.dolbeaultCohomology E M ℂ k k :=
  TauCeti.bottChernCohomology.toDolbeault k k
    (TauCeti.bottChernCohomology.mk k k (kahlerWedgeBottChernForm hτ))

theorem kahlerWedgeDolbeaultClass_def {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) :
    kahlerWedgeDolbeaultClass hτ = TauCeti.bottChernCohomology.toDolbeault k k
      (TauCeti.bottChernCohomology.mk k k (kahlerWedgeBottChernForm hτ)) := by rfl

/-- At every point `x : M`, the fiber of `kahlerBottChernForm hσ` is strictly `(1, 1)`-positive. -/
theorem isStrictlyPosPPForm_kahlerBottChernForm_fiber {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) :
    TauCeti.IsStrictlyPosPPForm (stdComplexEnd E) 1 ((kahlerBottChernForm hσ).1.1.1 x) := by
  have hon := ((SmoothTwoForm.isKahler_iff_isClosed_and_isStrictlyPosPPFormOn σ).mp hσ).2.2 x
    (mem_univ x)
  rwa [toEndomorphism_ofComplexManifold, ← stdComplexEnd_def] at hon

/-- Conjugation-invariance of `kahlerBottChernForm hσ`. -/
@[simp]
theorem conjTypeEquiv_kahlerBottChernForm {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    conjTypeEquiv 1 1 (kahlerBottChernForm hσ).1 = (kahlerBottChernForm hσ).1 := by
  apply Subtype.ext
  have hc1 : ∀ {m : ℕ} (hm : m = m) (η : SmoothForm 𝓘(ℝ, E) M ℂ m),
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hm η = η := fun _ _ ↦ rfl
  rw [coe_conjTypeEquiv, coe_kahlerBottChernForm, hc1, mapCoeff_conj_ofReal_aux]

/-- Conjugation-invariance of `kahlerWedgeBottChernForm hτ`. -/
@[simp]
theorem conjTypeEquiv_kahlerWedgeBottChernForm {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) :
    conjTypeEquiv k k (kahlerWedgeBottChernForm hτ).1 = (kahlerWedgeBottChernForm hτ).1 := by
  apply Subtype.ext
  have hc1 : ∀ {m : ℕ} (hm : m = m) (η : SmoothForm 𝓘(ℝ, E) M ℂ m),
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hm η = η := fun _ _ ↦ rfl
  rw [coe_conjTypeEquiv, coe_kahlerWedgeBottChernForm, hc1, ← SmoothForm.mapCoeff_cast,
    mapCoeff_conj_ofReal_aux]

/-- Conjugation-invariance of `kahlerDolbeaultClass hσ` on a `∂∂bar`-manifold. -/
@[simp]
theorem conjEquiv_kahlerDolbeaultClass {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    [TauCeti.IsDdbarManifold E M] :
    TauCeti.dolbeaultCohomology.conjEquiv 1 1 (kahlerDolbeaultClass hσ) =
      kahlerDolbeaultClass hσ := by
  rw [kahlerDolbeaultClass, TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault,
    TauCeti.bottChernCohomology.conjEquiv_mk]
  exact congrArg (TauCeti.bottChernCohomology.toDolbeault 1 1)
    (congrArg (TauCeti.bottChernCohomology.mk 1 1) (Subtype.ext
      ((TauCeti.BottChern.coe_closedFormsConjEquiv 1 1 _).trans
        (conjTypeEquiv_kahlerBottChernForm hσ))))

/-- Conjugation-invariance of `kahlerWedgeDolbeaultClass hτ` on a `∂∂bar`-manifold. -/
@[simp]
theorem conjEquiv_kahlerWedgeDolbeaultClass {k : ℕ} {τ : Fin k → SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : ∀ i, (τ i).IsKahler E) [TauCeti.IsDdbarManifold E M] :
    TauCeti.dolbeaultCohomology.conjEquiv k k (kahlerWedgeDolbeaultClass hτ) =
      kahlerWedgeDolbeaultClass hτ := by
  rw [kahlerWedgeDolbeaultClass, TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault,
    TauCeti.bottChernCohomology.conjEquiv_mk]
  exact congrArg (TauCeti.bottChernCohomology.toDolbeault k k)
    (congrArg (TauCeti.bottChernCohomology.mk k k) (Subtype.ext
      ((TauCeti.BottChern.coe_closedFormsConjEquiv k k _).trans
        (conjTypeEquiv_kahlerWedgeBottChernForm hτ))))

end KahlerBridgeAndWitnesses

end ComplexGeometry
