module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.SylvesterSignature

/-!
# Abstract Graded Pairing Spaces, Hard Lefschetz, and Hodge–Riemann Relations

This file develops the purely linear-algebraic Hodge theory used in the Elias–Williamson proof of
positivity of Kazhdan–Lusztig polynomials:
1. `GradedPairingSpace`, `IsLefschetzOp`, `IsHardLefschetz`, `primitiveSubspace`, `hodgeSign`, and
   `IsHodgeRiemann`.
2. Sylvester positive inertia index (`posIndex`) via the finite-dimensional real spectral theorem,
   including orthogonal additivity, isotropic-complement signature computation, and constancy along
   nondegenerate affine pencils on preconnected subsets of `ℝ`.
3. The exact extension theorem (`hodgeRiemann_of_extension`) for a short exact sequence
   `0 → U(-1) → V → U(1) → 0` with `N = j ∘ q`, and its split totally isotropic specialization
   (`hardLefschetz_of_split_extension`, `hodgeRiemann_of_split_extension`).
4. Orthogonal direct summand inheritance of Hard Lefschetz and Hodge–Riemann relations.
-/

namespace SoergelHodge

@[expose] public section

/-! ### Section 1: Graded Pairing Spaces, Hard Lefschetz, and Hodge–Riemann -/

/-- A finite-dimensional `ℤ`-graded real vector space equipped with a symmetric nondegenerate
degree-`0` bilinear pairing. -/
structure GradedPairingSpace where
  /-- Underlying vector space. -/
  Carrier : Type*
  /-- Additive group structure on `Carrier`. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- Real vector space structure on `Carrier`. -/
  [moduleR : Module ℝ Carrier]
  /-- Finite-dimensionality over `ℝ`. -/
  [finite : Module.Finite ℝ Carrier]
  /-- Homogeneous subspace of degree `d`. -/
  deg : ℤ → Submodule ℝ Carrier
  /-- Homogeneous projection onto degree `d`. -/
  comp : ℤ → Carrier →ₗ[ℝ] Carrier
  /-- `comp d x` lies in degree `d`. -/
  comp_mem : ∀ d x, comp d x ∈ deg d
  /-- `comp` is the identity on `deg d` and zero on other degrees. -/
  comp_of_mem : ∀ {d₁ d₂ x}, x ∈ deg d₁ → comp d₂ x = if d₁ = d₂ then x else 0
  /-- Every element is a finite sum of its homogeneous components. -/
  sum_comp : ∀ x, ∃ s : Finset ℤ, ∑ d ∈ s, comp d x = x
  /-- Symmetric bilinear pairing. -/
  pair : Carrier →ₗ[ℝ] Carrier →ₗ[ℝ] ℝ
  /-- Symmetry of `pair`. -/
  pair_symm : ∀ x y, pair x y = pair y x
  /-- `pair` vanishes on pairs of degrees not summing to `0`. -/
  pair_deg : ∀ {d₁ d₂ x y}, x ∈ deg d₁ → y ∈ deg d₂ → d₁ + d₂ ≠ 0 → pair x y = 0
  /-- Nondegeneracy of `pair`. -/
  pair_nondegen : ∀ x, (∀ y, pair x y = 0) → x = 0

attribute [instance] GradedPairingSpace.addCommGroup GradedPairingSpace.moduleR
  GradedPairingSpace.finite

namespace GradedPairingSpace

variable (V : GradedPairingSpace)

/-- `comp d x = x` for `x ∈ V.deg d`. -/
lemma comp_eq_self_of_mem {d : ℤ} {x : V.Carrier} (hx : x ∈ V.deg d) :
    V.comp d x = x := by
  simp [V.comp_of_mem hx]

/-- `comp d₂ x = 0` when `x ∈ V.deg d₁` and `d₁ ≠ d₂`. -/
lemma comp_eq_zero_of_ne {d₁ d₂ : ℤ} {x : V.Carrier} (hx : x ∈ V.deg d₁) (hne : d₁ ≠ d₂) :
    V.comp d₂ x = 0 := by
  simp [V.comp_of_mem hx, hne]

/-- Nondegeneracy of `V.pair` between opposite degrees `d` and `-d`. -/
lemma eq_zero_of_pair_deg_eq_zero {d : ℤ} {x : V.Carrier} (hx : x ∈ V.deg d)
    (h : ∀ y ∈ V.deg (-d), V.pair x y = 0) : x = 0 := by
  apply V.pair_nondegen
  intro y
  obtain ⟨s, hs⟩ := V.sum_comp y
  rw [← hs, map_sum]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : e = -d
  · subst he; exact h _ (V.comp_mem (-d) y)
  · exact V.pair_deg hx (V.comp_mem e y) (by omega)

/-- The pairing map from `V.deg d` to the dual of `V.deg (-d)` is injective. -/
lemma pair_deg_injective (d : ℤ) :
    Function.Injective
      (fun x : V.deg d ↦
        (V.pair x.1).comp (V.deg (-d)).subtype) := by
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply V.eq_zero_of_pair_deg_eq_zero (Submodule.sub_mem _ x.2 y.2)
  intro z hz
  have h := LinearMap.congr_fun hxy ⟨z, hz⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- Opposite graded pieces have equal dimension. -/
theorem finrank_deg_eq_neg (d : ℤ) :
    Module.finrank ℝ (V.deg d) = Module.finrank ℝ (V.deg (-d)) := by
  have hle : ∀ e : ℤ, Module.finrank ℝ (V.deg e) ≤ Module.finrank ℝ (V.deg (-e)) := fun e ↦ by
    let φ : V.deg e →ₗ[ℝ] Module.Dual ℝ (V.deg (-e)) :=
      { toFun := fun x ↦ (V.pair x.1).comp (V.deg (-e)).subtype
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun r x ↦ by ext z; simp }
    have hinj : Function.Injective φ := V.pair_deg_injective e
    calc Module.finrank ℝ (V.deg e)
        ≤ Module.finrank ℝ (Module.Dual ℝ (V.deg (-e))) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℝ (V.deg (-e)) := Subspace.dual_finrank_eq
  have h2 := hle (-d)
  rw [neg_neg] at h2
  exact le_antisymm (hle d) h2

/-- Since `V.Carrier` is finite-dimensional, `V.deg d = ⊥` for all sufficiently large `|d|`. -/
theorem exists_deg_eq_bot : ∃ N : ℕ, ∀ d : ℤ, (N : ℤ) < |d| → V.deg d = ⊥ := by
  classical
  let b := Module.finBasis ℝ V.Carrier
  let s : Finset ℤ := Finset.univ.biUnion fun i ↦ (V.sum_comp (b i)).choose
  let N : ℕ := s.sup fun d ↦ d.natAbs
  refine ⟨N, fun d hd ↦ ?_⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hcomp : V.comp d x = 0 := by
    rw [← b.sum_repr x, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    suffices hbi : V.comp d (b i) = 0 by rw [hbi, smul_zero]
    have hsi := (V.sum_comp (b i)).choose_spec
    rw [← hsi, map_sum]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hes : e ∈ s := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
    have hle : e.natAbs ≤ N := Finset.le_sup (f := fun d : ℤ ↦ d.natAbs) hes
    have habs : |e| ≤ (N : ℤ) := by
      have h1 : (e.natAbs : ℤ) = |e| := Int.natCast_natAbs e
      omega
    have hne : e ≠ d := by intro h; subst h; omega
    exact V.comp_eq_zero_of_ne (V.comp_mem e (b i)) hne
  rwa [V.comp_eq_self_of_mem hx] at hcomp

end GradedPairingSpace

/-- A degree-`+2`, self-adjoint linear endomorphism of a `GradedPairingSpace`. -/
structure IsLefschetzOp (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) : Prop where
  /-- `L` increases degree by `2`. -/
  deg : ∀ {d x}, x ∈ V.deg d → L x ∈ V.deg (d + 2)
  /-- `L` is self-adjoint with respect to `V.pair`. -/
  selfAdj : ∀ x y, V.pair (L x) y = V.pair x (L y)

namespace IsLefschetzOp

variable {V : GradedPairingSpace} {L L₁ L₂ : V.Carrier →ₗ[ℝ] V.Carrier}

lemma pow_deg (hL : IsLefschetzOp V L) (k : ℕ) {d : ℤ} {x : V.Carrier} (hx : x ∈ V.deg d) :
    (L ^ k) x ∈ V.deg (d + 2 * (k : ℤ)) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := hL.deg ih
    convert h using 2
    omega

lemma pow_selfAdj (hL : IsLefschetzOp V L) (k : ℕ) (x y : V.Carrier) :
    V.pair ((L ^ k) x) y = V.pair x ((L ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    calc V.pair ((L ^ (k + 1)) x) y
        = V.pair (L ((L ^ k) x)) y := by rw [pow_succ', mul_apply_eq_comp]
      _ = V.pair ((L ^ k) x) (L y) := hL.selfAdj _ _
      _ = V.pair x ((L ^ k) (L y)) := ih x (L y)
      _ = V.pair x ((L ^ (k + 1)) y) := by rw [pow_succ, mul_apply_eq_comp]

lemma add (h₁ : IsLefschetzOp V L₁) (h₂ : IsLefschetzOp V L₂) :
    IsLefschetzOp V (L₁ + L₂) where
  deg hx := Submodule.add_mem _ (h₁.deg hx) (h₂.deg hx)
  selfAdj x y := by simp [h₁.selfAdj, h₂.selfAdj]

lemma smul (t : ℝ) (hL : IsLefschetzOp V L) : IsLefschetzOp V (t • L) where
  deg hx := Submodule.smul_mem _ t (hL.deg hx)
  selfAdj x y := by simp [hL.selfAdj]

lemma zero : IsLefschetzOp V (0 : V.Carrier →ₗ[ℝ] V.Carrier) where
  deg _ := Submodule.zero_mem _
  selfAdj _ _ := by simp

end IsLefschetzOp

/-- Hard Lefschetz property for a Lefschetz operator `L` on `V`: `L^d : V^{-d} → V^d` is
injective (hence bijective by `finrank_deg_eq_neg`) for every `d : ℕ`. -/
def IsHardLefschetz (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) : Prop :=
  IsLefschetzOp V L ∧ ∀ d : ℕ, ∀ x ∈ V.deg (-(d : ℤ)), (L ^ d) x = 0 → x = 0

/-- The restricted linear map `L^d : V^{-d} → V^d`. -/
def lefschetzDegMap {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hL : IsLefschetzOp V L) (d : ℕ) : V.deg (-(d : ℤ)) →ₗ[ℝ] V.deg (d : ℤ) where
  toFun x := ⟨(L ^ d) x.1, by
    have h := hL.pow_deg d x.2
    convert h using 2
    omega⟩
  map_add' x y := Subtype.ext (map_add (L ^ d) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (L ^ d) r x.1)

namespace IsHardLefschetz

variable {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}

lemma degMap_bijective (hHL : IsHardLefschetz V L) (d : ℕ) :
    Function.Bijective (lefschetzDegMap hHL.1 d) := by
  have hinj : Function.Injective (lefschetzDegMap hHL.1 d) := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hHL.2 d (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2)
    rw [map_sub]
    have h := congrArg Subtype.val hxy
    exact sub_eq_zero.mpr h
  have hdim : Module.finrank ℝ (V.deg (-(d : ℤ))) = Module.finrank ℝ (V.deg (d : ℤ)) := by
    have h := V.finrank_deg_eq_neg (-(d : ℤ))
    rwa [neg_neg] at h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

lemma surjective (hHL : IsHardLefschetz V L) (d : ℕ) {y : V.Carrier} (hy : y ∈ V.deg (d : ℤ)) :
    ∃ x ∈ V.deg (-(d : ℤ)), (L ^ d) x = y := by
  obtain ⟨⟨x, hx⟩, hxy⟩ := (hHL.degMap_bijective d).2 ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

lemma injective_of_le (hHL : IsHardLefschetz V L) {d k : ℕ} (hk : k ≤ d)
    {x : V.Carrier} (hx : x ∈ V.deg (-(d : ℤ))) (h0 : (L ^ k) x = 0) : x = 0 := by
  apply hHL.2 d x hx
  rw [← Nat.sub_add_cancel hk, pow_add, mul_apply_eq_comp, h0, map_zero]

lemma step_injective (hHL : IsHardLefschetz V L) (d : ℕ)
    {x : V.Carrier} (hx : x ∈ V.deg (-((d + 2 : ℕ) : ℤ))) (h0 : L x = 0) : x = 0 := by
  apply hHL.injective_of_le (k := 1) (by omega) hx
  simpa using h0

end IsHardLefschetz

/-- The primitive subspace `P_d(L) = {x ∈ V^{-d} | L^{d+1} x = 0}` as a submodule of `V.Carrier`. -/
def primitiveSubspace (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) (d : ℕ) :
    Submodule ℝ V.Carrier where
  carrier := {x | x ∈ V.deg (-(d : ℤ)) ∧ (L ^ (d + 1)) x = 0}
  add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  smul_mem' := fun r _ ha ↦ ⟨Submodule.smul_mem _ r ha.1, by rw [map_smul, ha.2, smul_zero]⟩

/-- The primitive subspace viewed as a submodule of `V.deg (-d)`. -/
def primitiveDeg (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) (d : ℕ) :
    Submodule ℝ (V.deg (-(d : ℤ))) where
  carrier := {x | (L ^ (d + 1)) x.1 = 0}
  add_mem' := fun ha hb ↦ by change (L ^ (d + 1)) (_ + _) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' := fun r _ ha ↦ by change (L ^ (d + 1)) (r • _) = 0; rw [map_smul, ha, smul_zero]

/-- The degree-`+2` step map `L : V^{-(d+2)} → V^{-d}`. -/
def stepDegMap {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hL : IsLefschetzOp V L) (d : ℕ) :
    V.deg (-((d + 2 : ℕ) : ℤ)) →ₗ[ℝ] V.deg (-(d : ℤ)) where
  toFun y := ⟨L y.1, by
    have h := hL.deg y.2
    convert h using 2
    omega⟩
  map_add' x y := Subtype.ext (map_add L x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul L r x.1)

/-- The image of `L : V^{-(d+2)} → V^{-d}` viewed as a submodule of `V.deg (-d)`. -/
def imageStepDeg {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hL : IsLefschetzOp V L) (d : ℕ) : Submodule ℝ (V.deg (-(d : ℤ))) :=
  LinearMap.range (stepDegMap hL d)

/-- The symmetric Lefschetz bilinear form `(x, y) ↦ V.pair x (L^d y)` on `V.deg (-d)`. -/
def lefschetzForm (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) (d : ℕ) :
    V.deg (-(d : ℤ)) →ₗ[ℝ] V.deg (-(d : ℤ)) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ V.pair x.1 ((L ^ d) y.1)
      map_add' := fun y₁ y₂ ↦ by simp [map_add]
      map_smul' := fun r y ↦ by simp [map_smul] }
  map_add' x₁ x₂ := by ext y; simp
  map_smul' r x := by ext y; simp

lemma lefschetzForm_symm {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hL : IsLefschetzOp V L) (d : ℕ) (x y : V.deg (-(d : ℤ))) :
    lefschetzForm V L d x y = lefschetzForm V L d y x := by
  simp only [lefschetzForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hL.pow_selfAdj, V.pair_symm]

lemma lefschetzForm_nondegen {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hHL : IsHardLefschetz V L) (d : ℕ) (x : V.deg (-(d : ℤ)))
    (h : ∀ y : V.deg (-(d : ℤ)), lefschetzForm V L d x y = 0) : x = 0 := by
  apply Subtype.ext
  apply V.eq_zero_of_pair_deg_eq_zero x.2
  intro z hz
  have hz' : z ∈ V.deg (d : ℤ) := by convert hz using 2; omega
  obtain ⟨y, hy, rfl⟩ := hHL.surjective d hz'
  exact h ⟨y, hy⟩

/-- Lefschetz decomposition on `V.deg (-d)`: `V^{-d} = P_d(L) ⊕ L(V^{-(d+2)})`, orthogonal for
`lefschetzForm V L d`. -/
lemma isCompl_primitiveDeg_imageStepDeg {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hHL : IsHardLefschetz V L) (d : ℕ) :
    IsCompl (primitiveDeg V L d) (imageStepDeg hHL.1 d) := by
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxp, ⟨y, hxy⟩⟩
    have hy0 : (L ^ (d + 2)) y.1 = 0 := by
      have h1 : L y.1 = x.1 := congrArg Subtype.val hxy
      rw [pow_succ, mul_apply_eq_comp, h1]
      exact hxp
    have hy : y.1 = 0 := hHL.2 (d + 2) y.1 y.2 hy0
    apply Subtype.ext
    rw [← congrArg Subtype.val hxy]
    change L y.1 = 0
    rw [hy, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx' : (L ^ (d + 1)) x.1 ∈ V.deg ((d + 2 : ℕ) : ℤ) := by
      have h := hHL.1.pow_deg (d + 1) x.2
      convert h using 2
      omega
    obtain ⟨y, hy, hLy⟩ := hHL.surjective (d + 2) hx'
    let Ly : V.deg (-(d : ℤ)) := stepDegMap hHL.1 d ⟨y, hy⟩
    have hp : x - Ly ∈ primitiveDeg V L d := by
      change (L ^ (d + 1)) (x.1 - L y) = 0
      rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, hLy, sub_self]
    have him : Ly ∈ imageStepDeg hHL.1 d := ⟨⟨y, hy⟩, rfl⟩
    have hsum : x = (x - Ly) + Ly := (sub_add_cancel x Ly).symm
    rw [hsum]
    exact Submodule.add_mem_sup hp him

lemma lefschetzForm_orth_primitive_imageStep {V : GradedPairingSpace}
    {L : V.Carrier →ₗ[ℝ] V.Carrier} (hL : IsLefschetzOp V L) (d : ℕ)
    {p z : V.deg (-(d : ℤ))} (hp : p ∈ primitiveDeg V L d) (hz : z ∈ imageStepDeg hL d) :
    lefschetzForm V L d p z = 0 := by
  obtain ⟨y, rfl⟩ := hz
  change V.pair p.1 ((L ^ d) (L y.1)) = 0
  rw [← mul_apply_eq_comp, ← pow_succ, ← hL.pow_selfAdj, hp, map_zero, LinearMap.zero_apply]

lemma finrank_imageStepDeg {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hHL : IsHardLefschetz V L) (d : ℕ) :
    Module.finrank ℝ (imageStepDeg hHL.1 d) = Module.finrank ℝ (V.deg (-((d + 2 : ℕ) : ℤ))) := by
  have hinj : Function.Injective (stepDegMap hHL.1 d) := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hHL.step_injective d (Submodule.sub_mem _ x.2 y.2)
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
  exact LinearMap.finrank_range_of_inj hinj

lemma finrank_primitiveDeg_add {V : GradedPairingSpace} {L : V.Carrier →ₗ[ℝ] V.Carrier}
    (hHL : IsHardLefschetz V L) (d : ℕ) :
    Module.finrank ℝ (primitiveDeg V L d) + Module.finrank ℝ (V.deg (-((d + 2 : ℕ) : ℤ))) =
      Module.finrank ℝ (V.deg (-(d : ℤ))) := by
  rw [← finrank_imageStepDeg hHL d]
  have hc := isCompl_primitiveDeg_imageStepDeg hHL d
  have h := Submodule.finrank_sup_add_finrank_inf_eq (primitiveDeg V L d) (imageStepDeg hHL.1 d)
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

/-- The Hodge–Riemann sign `(-1)^{⌊(p - d)/2⌋}` (using Euclidean division `/ 2` on `ℤ`). -/
noncomputable def hodgeSign (p : ℤ) (d : ℕ) : ℝ := (-1 : ℝ) ^ ((p - (d : ℤ)) / 2)

lemma hodgeSign_sq (p : ℤ) (d : ℕ) : hodgeSign p d * hodgeSign p d = 1 := by
  rw [hodgeSign, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

lemma hodgeSign_ne_zero (p : ℤ) (d : ℕ) : hodgeSign p d ≠ 0 := by
  intro h; have := hodgeSign_sq p d; rw [h, zero_mul] at this; norm_num at this

lemma hodgeSign_succ_succ (p : ℤ) (d : ℕ) : hodgeSign (p + 1) (d + 1) = hodgeSign p d := by
  simp only [hodgeSign, Nat.cast_succ]
  congr 2; omega

lemma hodgeSign_succ_eq_neg (p : ℤ) (d : ℕ) : hodgeSign (p + 1) d = -hodgeSign p (d + 1) := by
  simp only [hodgeSign, Nat.cast_succ]
  have h : (p + 1 - (d : ℤ)) / 2 = (p - ((d : ℤ) + 1)) / 2 + 1 := by omega
  rw [h, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

lemma hodgeSign_add_two (p : ℤ) (d : ℕ) : hodgeSign p (d + 2) = -hodgeSign p d := by
  simp only [hodgeSign, Nat.cast_add, Nat.cast_ofNat]
  have h : (p - (d : ℤ)) / 2 = (p - ((d : ℤ) + 2)) / 2 + 1 := by omega
  rw [h, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

lemma hodgeSign_add_two_mul (p k : ℤ) (d : ℕ) :
    hodgeSign (p + 2 * k) d = (-1 : ℝ) ^ k * hodgeSign p d := by
  simp only [hodgeSign]
  have h : (p + 2 * k - (d : ℤ)) / 2 = k + (p - (d : ℤ)) / 2 := by omega
  rw [h, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

@[simp] lemma hodgeSign_self (d : ℕ) : hodgeSign (d : ℤ) d = 1 := by
  simp [hodgeSign]

lemma hodgeSign_pred_of_pos (p : ℤ) {d : ℕ} (hd : 0 < d) :
    hodgeSign (p + 1) d = hodgeSign p (d - 1) := by
  cases d with
  | zero => omega
  | succ k => exact hodgeSign_succ_succ p k

/-- Hodge–Riemann bilinear relations for `(V, L)` with parity parameter `p : ℤ`. -/
def IsHodgeRiemann (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) (p : ℤ) : Prop :=
  ∀ d : ℕ, ∀ x ∈ primitiveSubspace V L d, x ≠ 0 →
    0 < hodgeSign p d * V.pair x ((L ^ d) x)

lemma isHodgeRiemann_iff_deg (V : GradedPairingSpace) (L : V.Carrier →ₗ[ℝ] V.Carrier) (p : ℤ) :
    IsHodgeRiemann V L p ↔
      ∀ d : ℕ, ∀ x : V.deg (-(d : ℤ)), x ∈ primitiveDeg V L d → x ≠ 0 →
        0 < hodgeSign p d * lefschetzForm V L d x x := by
  constructor
  · intro hHR d x hx hne
    exact hHR d x.1 ⟨x.2, hx⟩ (fun h0 ↦ hne (Subtype.ext h0))
  · intro h d x hx hne
    exact h d ⟨x, hx.1⟩ hx.2 (fun h0 ↦ hne (congrArg Subtype.val h0))

/-! ### Section 3: The Exact Extension Theorem -/

/-- An exact sequence `0 → U(-1) →[j] V →[q] U(1) → 0` of `GradedPairingSpace`s compatible with
Lefschetz operators `L_U` and `L_V`. -/
structure LefschetzExtension (U V : GradedPairingSpace)
    (L_U : U.Carrier →ₗ[ℝ] U.Carrier) (L_V : V.Carrier →ₗ[ℝ] V.Carrier) where
  /-- Degree-`+1` inclusion `U(-1) → V`. -/
  j : U.Carrier →ₗ[ℝ] V.Carrier
  /-- Degree-`+1` surjection `V → U(1)`. -/
  q : V.Carrier →ₗ[ℝ] U.Carrier
  /-- `j` shifts degree by `+1`. -/
  j_deg : ∀ {d x}, x ∈ U.deg d → j x ∈ V.deg (d + 1)
  /-- `j` is injective. -/
  j_inj : Function.Injective j
  /-- `q` shifts degree by `+1`. -/
  q_deg : ∀ {d x}, x ∈ V.deg d → q x ∈ U.deg (d + 1)
  /-- `q` is surjective. -/
  q_surj : Function.Surjective q
  /-- Exactness in the middle: `ker q = range j`. -/
  exact : ∀ v, q v = 0 ↔ ∃ u, j u = v
  /-- Adjointness of `j` and `q` with respect to the pairings. -/
  adj : ∀ u v, V.pair (j u) v = U.pair u (q v)
  /-- `L_V` intertwines `L_U` along `j`. -/
  j_comm : ∀ u, L_V (j u) = j (L_U u)
  /-- `L_U` intertwines `L_V` along `q`. -/
  q_comm : ∀ v, q (L_V v) = L_U (q v)

namespace LefschetzExtension

section
variable {U V : GradedPairingSpace}
  {L_U : U.Carrier →ₗ[ℝ] U.Carrier} {L_V : V.Carrier →ₗ[ℝ] V.Carrier}
  (E : LefschetzExtension U V L_U L_V)

/-- The nilpotent degree-`+2` operator `N = j ∘ q` on `V`. -/
def nilpOp : V.Carrier →ₗ[ℝ] V.Carrier := E.j.comp E.q

lemma q_j (u : U.Carrier) : E.q (E.j u) = 0 := (E.exact (E.j u)).mpr ⟨u, rfl⟩

lemma nilpOp_comp_self : E.nilpOp * E.nilpOp = 0 := by
  ext v; simp [nilpOp, E.q_j]

lemma nilpOp_apply (v : V.Carrier) : E.nilpOp v = E.j (E.q v) := rfl

lemma nilpOp_isLefschetz : IsLefschetzOp V E.nilpOp where
  deg {d _} hx := by
    have heq : d + 1 + 1 = d + 2 := by omega
    rw [← heq]
    exact E.j_deg (E.q_deg hx)
  selfAdj x y := by
    simp only [nilpOp, LinearMap.comp_apply, E.adj]
    rw [U.pair_symm, ← E.adj, V.pair_symm]

lemma comm_nilpOp : L_V * E.nilpOp = E.nilpOp * L_V := by
  ext v
  simp only [mul_apply_eq_comp, nilpOp, LinearMap.comp_apply, E.j_comm, E.q_comm]

lemma pow_j (k : ℕ) (u : U.Carrier) : (L_V ^ k) (E.j u) = E.j ((L_U ^ k) u) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, E.j_comm]

lemma q_pow (k : ℕ) (v : V.Carrier) : E.q ((L_V ^ k) v) = (L_U ^ k) (E.q v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, E.q_comm, ih]

lemma pow_comm_nilpOp (k : ℕ) : L_V ^ k * E.nilpOp = E.nilpOp * L_V ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, E.comm_nilpOp, mul_assoc]

/-- Binomial expansion `(L_V + s • N)^{k+1} = L_V^{k+1} + (k+1) s • L_V^k N` using `N^2 = 0`. -/
lemma add_smul_nilpOp_pow_succ (s : ℝ) (k : ℕ) :
    (L_V + s • E.nilpOp) ^ (k + 1) =
      L_V ^ (k + 1) + (((k + 1 : ℕ) : ℝ) * s) • (L_V ^ k * E.nilpOp) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, add_mul, mul_add, mul_add, ← pow_succ', smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    have h1 : L_V * (L_V ^ k * E.nilpOp) = L_V ^ (k + 1) * E.nilpOp := by
      rw [← mul_assoc, ← pow_succ']
    have h2 : E.nilpOp * L_V ^ (k + 1) = L_V ^ (k + 1) * E.nilpOp :=
      (E.pow_comm_nilpOp (k + 1)).symm
    have h3 : E.nilpOp * (L_V ^ k * E.nilpOp) = 0 := by
      rw [← mul_assoc, ← E.pow_comm_nilpOp k, mul_assoc, E.nilpOp_comp_self, mul_zero]
    rw [h1, h2, h3, smul_zero, smul_zero, add_zero, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

lemma add_smul_nilpOp_pow_j (s : ℝ) (k : ℕ) (u : U.Carrier) :
    ((L_V + s • E.nilpOp) ^ k) (E.j u) = E.j ((L_U ^ k) u) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [E.add_smul_nilpOp_pow_succ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      nilpOp, LinearMap.comp_apply, E.q_j, map_zero, smul_zero, add_zero, E.pow_j]

lemma q_add_smul_nilpOp_pow (s : ℝ) (k : ℕ) (v : V.Carrier) :
    E.q (((L_V + s • E.nilpOp) ^ k) v) = (L_U ^ k) (E.q v) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [E.add_smul_nilpOp_pow_succ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      map_add, map_smul, E.q_pow, nilpOp, LinearMap.comp_apply, E.q_j, map_zero, smul_zero,
      add_zero]

lemma j_comp_eq (d : ℤ) (u : U.Carrier) : E.j (U.comp d u) = V.comp (d + 1) (E.j u) := by
  obtain ⟨s, hs⟩ := U.sum_comp u
  conv_rhs => rw [← hs, map_sum, map_sum]
  symm
  by_cases hd : d ∈ s
  · rw [Finset.sum_eq_single d]
    · exact V.comp_eq_self_of_mem (E.j_deg (U.comp_mem d u))
    · intro e _ hed
      exact V.comp_eq_zero_of_ne (E.j_deg (U.comp_mem e u)) (by omega)
    · intro h; exact absurd hd h
  · have hzero : U.comp d u = 0 := by
      conv_lhs => rw [← hs, map_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      exact U.comp_eq_zero_of_ne (U.comp_mem e u) (fun h ↦ hd (h ▸ he))
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    exact V.comp_eq_zero_of_ne (E.j_deg (U.comp_mem e u))
      (fun h ↦ hd ((by omega : e = d) ▸ he))

lemma q_comp_eq (d : ℤ) (v : V.Carrier) : E.q (V.comp d v) = U.comp (d + 1) (E.q v) := by
  obtain ⟨s, hs⟩ := V.sum_comp v
  conv_rhs => rw [← hs, map_sum, map_sum]
  symm
  by_cases hd : d ∈ s
  · rw [Finset.sum_eq_single d]
    · exact U.comp_eq_self_of_mem (E.q_deg (V.comp_mem d v))
    · intro e _ hed
      exact U.comp_eq_zero_of_ne (E.q_deg (V.comp_mem e v)) (by omega)
    · intro h; exact absurd hd h
  · have hzero : V.comp d v = 0 := by
      conv_lhs => rw [← hs, map_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      exact V.comp_eq_zero_of_ne (V.comp_mem e v) (fun h ↦ hd (h ▸ he))
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    exact U.comp_eq_zero_of_ne (E.q_deg (V.comp_mem e v))
      (fun h ↦ hd ((by omega : e = d) ▸ he))

/-- The restricted injective map `j : U^{-(d+1)} → V^{-d}`. -/
def jDeg (d : ℕ) : U.deg (-((d + 1 : ℕ) : ℤ)) →ₗ[ℝ] V.deg (-(d : ℤ)) where
  toFun u := ⟨E.j u.1, by have h := E.j_deg u.2; convert h using 2; omega⟩
  map_add' x y := Subtype.ext (map_add E.j x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul E.j r x.1)

/-- The restricted surjective map `q : V^{-d} → U^{1 - d}`. -/
def qDeg (d : ℕ) : V.deg (-(d : ℤ)) →ₗ[ℝ] U.deg (1 - (d : ℤ)) where
  toFun v := ⟨E.q v.1, by have h := E.q_deg v.2; convert h using 2; omega⟩
  map_add' x y := Subtype.ext (map_add E.q x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul E.q r x.1)

lemma jDeg_injective (d : ℕ) : Function.Injective (E.jDeg d) := fun _ _ h ↦
  Subtype.ext (E.j_inj (congrArg Subtype.val h))

lemma qDeg_surjective (d : ℕ) : Function.Surjective (E.qDeg d) := by
  intro u
  obtain ⟨v, hv⟩ := E.q_surj u.1
  refine ⟨⟨V.comp (-(d : ℤ)) v, V.comp_mem _ v⟩, Subtype.ext ?_⟩
  change E.q (V.comp (-(d : ℤ)) v) = u.1
  rw [E.q_comp_eq, hv]
  have hmem : u.1 ∈ U.deg (-(d : ℤ) + 1) := by convert u.2 using 2; omega
  exact U.comp_eq_self_of_mem hmem

lemma ker_qDeg_eq_range_jDeg (d : ℕ) :
    LinearMap.ker (E.qDeg d) = LinearMap.range (E.jDeg d) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hv
    have hq0 : E.q v.1 = 0 := congrArg Subtype.val hv
    obtain ⟨u, hu⟩ := (E.exact v.1).mp hq0
    refine ⟨⟨U.comp (-((d + 1 : ℕ) : ℤ)) u, U.comp_mem _ u⟩, Subtype.ext ?_⟩
    change E.j (U.comp (-((d + 1 : ℕ) : ℤ)) u) = v.1
    rw [E.j_comp_eq, hu]
    have heq : -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by omega
    rw [heq]
    exact V.comp_eq_self_of_mem v.2
  · rintro ⟨u, rfl⟩
    exact Subtype.ext (E.q_j u.1)

end

lemma finrank_deg_eq {U V : GradedPairingSpace}
    {L_U : U.Carrier →ₗ[ℝ] U.Carrier} {L_V : V.Carrier →ₗ[ℝ] V.Carrier}
    (E : LefschetzExtension U V L_U L_V) (d : ℕ) :
    Module.finrank ℝ (V.deg (-(d : ℤ))) =
      Module.finrank ℝ (U.deg (-((d + 1 : ℕ) : ℤ))) +
        Module.finrank ℝ (U.deg (1 - (d : ℤ))) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (E.qDeg d)
  rw [LinearMap.range_eq_top.mpr (E.qDeg_surjective d), finrank_top, E.ker_qDeg_eq_range_jDeg,
    LinearMap.finrank_range_of_inj (E.jDeg_injective d)] at hrn
  omega

section
variable {U V : GradedPairingSpace}
  {L_U : U.Carrier →ₗ[ℝ] U.Carrier} {L_V : V.Carrier →ₗ[ℝ] V.Carrier}
  (E : LefschetzExtension U V L_U L_V)

/-- **Exact Extension Theorem**: If `0 → U(-1) → V → U(1) → 0` is an exact extension of graded
pairing spaces, `(U, L_U)` satisfies Hard Lefschetz and Hodge–Riemann with parity `p`, and
`(V, L_V + s • (j ∘ q))` satisfies Hard Lefschetz for all `s` in a preconnected, unbounded-above
subset `S ⊆ ℝ`, then `(V, L_V + s • (j ∘ q))` satisfies Hodge–Riemann with parity `p + 1` for all
`s ∈ S`. -/
theorem hodgeRiemann_of_extension {p : ℤ}
    (hHLU : IsHardLefschetz U L_U) (hHRU : IsHodgeRiemann U L_U p)
    (hLV : IsLefschetzOp V L_V)
    (S : Set ℝ) (hS : IsPreconnected S) (hUnb : ∀ M : ℝ, ∃ s ∈ S, M ≤ s)
    (hHLV : ∀ s ∈ S, IsHardLefschetz V (L_V + s • E.nilpOp)) :
    ∀ s ∈ S, IsHodgeRiemann V (L_V + s • E.nilpOp) (p + 1) := by
  -- Step 1: Compute the exact Sylvester positive index of the signed Lefschetz form in every degree
  have hpi : ∀ (d : ℕ), ∀ s ∈ S,
      posIndex (hodgeSign (p + 1) d • lefschetzForm V (L_V + s • E.nilpOp) d) =
        Module.finrank ℝ (U.deg (1 - (d : ℤ))) := by
    intro d
    let I : Submodule ℝ (V.deg (-(d : ℤ))) := LinearMap.range (E.jDeg d)
    have hfinI : Module.finrank ℝ I = Module.finrank ℝ (U.deg (-((d + 1 : ℕ) : ℤ))) :=
      LinearMap.finrank_range_of_inj (E.jDeg_injective d)
    have hsub : Module.finrank ℝ (V.deg (-(d : ℤ))) - Module.finrank ℝ I =
        Module.finrank ℝ (U.deg (1 - (d : ℤ))) := by
      have := E.finrank_deg_eq d; omega
    cases d with
    | zero =>
      intro s hs
      let B : V.deg 0 →ₗ[ℝ] V.deg 0 →ₗ[ℝ] ℝ :=
        hodgeSign (p + 1) 0 • lefschetzForm V (L_V + s • E.nilpOp) 0
      have hBsym : ∀ x y, B x y = B y x := fun x y ↦ by
        simp only [B, LinearMap.smul_apply, smul_eq_mul]
        rw [lefschetzForm_symm (hHLV s hs).1]
      have hBnd : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx ↦ by
        apply lefschetzForm_nondegen (hHLV s hs) 0 x
        intro y
        have hy := hx y
        simp only [B, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hy
        exact hy.resolve_left (hodgeSign_ne_zero (p + 1) 0)
      have hI_iso : ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
        rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
        change hodgeSign (p + 1) 0 * V.pair (E.j u₁.1) (E.j u₂.1) = 0
        rw [E.adj, E.q_j, map_zero, mul_zero]
      have hIperp : ∀ x : V.deg 0, x ∈ I ↔ ∀ y ∈ I, B x y = 0 := by
        intro x
        constructor
        · intro hx y hy; exact hI_iso x hx y hy
        · intro hx
          change x ∈ LinearMap.range (E.jDeg 0)
          rw [← E.ker_qDeg_eq_range_jDeg 0, LinearMap.mem_ker]
          apply Subtype.ext
          change E.q x.1 = 0
          have hqx_mem : E.q x.1 ∈ U.deg 1 := by
            have h := E.q_deg x.2; simpa using h
          apply U.eq_zero_of_pair_deg_eq_zero hqx_mem
          intro u hu
          have hxu := hx (E.jDeg 0 ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
          change hodgeSign (p + 1) 0 * V.pair x.1 (E.j u) = 0 at hxu
          rw [V.pair_symm, E.adj, U.pair_symm] at hxu
          exact (mul_eq_zero.mp hxu).resolve_left (hodgeSign_ne_zero (p + 1) 0)
      have hpos := posIndex_of_isotropic_posDef_comp B hBsym hBnd I I ⊥ le_rfl hIperp hI_iso
        bot_le (sup_bot_eq I) (fun _ hx hne ↦ absurd hx hne)
      change posIndex B = Module.finrank ℝ (U.deg 1)
      rw [hpos]
      simpa using hsub
    | succ k =>
      let A : V.deg (-((k + 1 : ℕ) : ℤ)) →ₗ[ℝ] V.deg (-((k + 1 : ℕ) : ℤ)) →ₗ[ℝ] ℝ :=
        hodgeSign (p + 1) (k + 1) • lefschetzForm V L_V (k + 1)
      let C : V.deg (-((k + 1 : ℕ) : ℤ)) →ₗ[ℝ] V.deg (-((k + 1 : ℕ) : ℤ)) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦
            { toFun := fun y ↦ hodgeSign (p + 1) (k + 1) * ((k + 1 : ℕ) : ℝ) *
                U.pair (E.q x.1) ((L_U ^ k) (E.q y.1))
              map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add]
              map_smul' := fun r y ↦ by simp [map_smul]; ring }
          map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, mul_add]
          map_smul' := fun r x ↦ by ext y; simp [map_smul]; ring }
      have hform_eq : ∀ s : ℝ,
          hodgeSign (p + 1) (k + 1) • lefschetzForm V (L_V + s • E.nilpOp) (k + 1) =
            A + s • C := by
        intro s
        ext x y
        simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, lefschetzForm,
          LinearMap.coe_mk, AddHom.coe_mk, A, C]
        rw [E.add_smul_nilpOp_pow_succ s k, LinearMap.add_apply, LinearMap.smul_apply,
          mul_apply_eq_comp, map_add, map_smul, smul_eq_mul, E.nilpOp_apply, E.pow_j,
          V.pair_symm x.1 (E.j _), E.adj, U.pair_symm]
        ring
      have hAsym : ∀ x y, A x y = A y x := fun x y ↦ by
        simp only [A, LinearMap.smul_apply, smul_eq_mul, lefschetzForm_symm hLV]
      have hCsym : ∀ x y, C x y = C y x := fun x y ↦ by
        simp only [C, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← hHLU.1.pow_selfAdj, U.pair_symm]
      have hndS : ∀ s ∈ S, ∀ x, (∀ y, (A + s • C) x y = 0) → x = 0 := by
        intro s hs x hx
        apply lefschetzForm_nondegen (hHLV s hs) (k + 1) x
        intro y
        have hy := hx y
        rw [← hform_eq s] at hy
        simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hy
        exact hy.resolve_left (hodgeSign_ne_zero (p + 1) (k + 1))
      have hconst := posIndex_const_of_nondegen_affine A C hAsym hCsym S hS hndS
      -- Construct `Iperp` and a complement `W` of `I` in `Iperp`
      let Iperp : Submodule ℝ (V.deg (-((k + 1 : ℕ) : ℤ))) :=
        { carrier := {v | (L_U ^ (k + 1)) (E.q v.1) = 0}
          add_mem' := fun ha hb ↦ by
            change (L_U ^ (k + 1)) (E.q (_ + _)) = 0; rw [map_add, map_add, ha, hb, add_zero]
          zero_mem' := by change (L_U ^ (k + 1)) (E.q 0) = 0; simp
          smul_mem' := fun r _ ha ↦ by
            change (L_U ^ (k + 1)) (E.q (r • _)) = 0; rw [map_smul, map_smul, ha, smul_zero] }
      have hI_le : I ≤ Iperp := by
        rintro _ ⟨u, rfl⟩
        change (L_U ^ (k + 1)) (E.q (E.j u.1)) = 0
        rw [E.q_j, map_zero]
      have hIperp_def : ∀ s : ℝ, ∀ x, x ∈ Iperp ↔ ∀ y ∈ I, (A + s • C) x y = 0 := by
        intro s x
        have hval : ∀ u : U.deg (-((k + 2 : ℕ) : ℤ)),
            (A + s • C) x (E.jDeg (k + 1) u) =
              hodgeSign (p + 1) (k + 1) * U.pair ((L_U ^ (k + 1)) (E.q x.1)) u.1 := by
          intro u
          rw [← hform_eq s]
          change hodgeSign (p + 1) (k + 1) *
            V.pair x.1 (((L_V + s • E.nilpOp) ^ (k + 1)) (E.j u.1)) = _
          rw [E.add_smul_nilpOp_pow_j, V.pair_symm, E.adj, U.pair_symm, ← hHLU.1.pow_selfAdj]
        constructor
        · rintro hx _ ⟨u, rfl⟩
          rw [hval u, hx, map_zero, LinearMap.zero_apply, mul_zero]
        · intro hx
          change (L_U ^ (k + 1)) (E.q x.1) = 0
          have hmem : (L_U ^ (k + 1)) (E.q x.1) ∈ U.deg ((k + 2 : ℕ) : ℤ) := by
            have h1 := E.q_deg x.2
            have h2 := hHLU.1.pow_deg (k + 1) h1
            convert h2 using 2; omega
          apply U.eq_zero_of_pair_deg_eq_zero hmem
          intro u hu
          have hu' : u ∈ U.deg (-((k + 2 : ℕ) : ℤ)) := by convert hu using 2
          have h1 := hx (E.jDeg (k + 1) ⟨u, hu'⟩) ⟨⟨u, hu'⟩, rfl⟩
          rw [hval ⟨u, hu'⟩] at h1
          exact (mul_eq_zero.mp h1).resolve_left (hodgeSign_ne_zero (p + 1) (k + 1))
      have hI_iso : ∀ s : ℝ, ∀ x ∈ I, ∀ y ∈ I, (A + s • C) x y = 0 := fun s x hx y hy ↦
        (hIperp_def s x).mp (hI_le hx) y hy
      -- Pick a complement `W` of `I` in `Iperp`
      obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl (I.comap Iperp.subtype)
      let W : Submodule ℝ (V.deg (-((k + 1 : ℕ) : ℤ))) := W₀.map Iperp.subtype
      have hW_le : W ≤ Iperp := by rintro _ ⟨w, _, rfl⟩; exact w.2
      have hIW_disj : I ⊓ W = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxI, ⟨w, hwW₀, rfl⟩⟩
        have hmem : w ∈ I.comap Iperp.subtype ⊓ W₀ := ⟨hxI, hwW₀⟩
        rw [hW₀.inf_eq_bot] at hmem
        exact congrArg Subtype.val hmem
      have hIW_sup : I ⊔ W = Iperp := by
        apply le_antisymm (sup_le hI_le hW_le)
        intro x hx
        have htop : (⟨x, hx⟩ : Iperp) ∈ I.comap Iperp.subtype ⊔ W₀ := by
          rw [hW₀.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
        have hsum : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
        rw [hsum]
        exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
      -- `C` is strictly positive definite on `W`
      have hCpos : ∀ w : W, w ≠ 0 → 0 < restrictForm C W w w := by
        intro w hwne
        have hqw_ne : E.q w.1.1 ≠ 0 := by
          intro hq0
          have hwI : w.1 ∈ I := by
            change w.1 ∈ LinearMap.range (E.jDeg (k + 1))
            rw [← E.ker_qDeg_eq_range_jDeg (k + 1), LinearMap.mem_ker]
            exact Subtype.ext hq0
          have hwbot : w.1 ∈ I ⊓ W := ⟨hwI, w.2⟩
          rw [hIW_disj] at hwbot
          exact hwne (Subtype.ext hwbot)
        have hqw_prim : E.q w.1.1 ∈ primitiveSubspace U L_U k := by
          refine ⟨?_, hW_le w.2⟩
          have h := E.q_deg w.1.2; convert h using 2; omega
        have hposU := hHRU k (E.q w.1.1) hqw_prim hqw_ne
        have hsign : hodgeSign (p + 1) (k + 1) = hodgeSign p k := hodgeSign_succ_succ p k
        change 0 < hodgeSign (p + 1) (k + 1) * ((k + 1 : ℕ) : ℝ) *
          U.pair (E.q w.1.1) ((L_U ^ k) (E.q w.1.1))
        rw [hsign]
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      obtain ⟨M, hM⟩ := exists_posDef_add_smul (restrictForm A W) (restrictForm C W)
        (fun x y ↦ hCsym x.1 y.1) hCpos
      obtain ⟨s₀, hs₀S, hMs₀⟩ := hUnb M
      have hW_pos : ∀ x ∈ W, x ≠ 0 → 0 < (A + s₀ • C) x x := fun x hx hne ↦ by
        simpa [restrictForm_apply] using hM s₀ hMs₀ ⟨x, hx⟩ (fun h ↦ hne (congrArg Subtype.val h))
      have hAs₀_sym : ∀ x y, (A + s₀ • C) x y = (A + s₀ • C) y x := fun x y ↦ by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hAsym x y, hCsym x y]
      have hpi_s₀ : posIndex (A + s₀ • C) = Module.finrank ℝ (U.deg (1 - ((k + 1 : ℕ) : ℤ))) := by
        rw [← hsub]
        exact posIndex_of_isotropic_posDef_comp (A + s₀ • C) hAs₀_sym (hndS s₀ hs₀S) I Iperp W
          hI_le (hIperp_def s₀) (hI_iso s₀) hW_le hIW_sup hW_pos
      intro s hs
      rw [hform_eq s, hconst s hs s₀ hs₀S, hpi_s₀]
  -- Step 2: Deduce positive definiteness on `primitiveDeg` from `hpi` and `posIndex_orth_decomp`
  intro s hs
  rw [isHodgeRiemann_iff_deg]
  intro d x hxp hxne
  set Ls := L_V + s • E.nilpOp
  have hHL : IsHardLefschetz V Ls := hHLV s hs
  let Bd : V.deg (-(d : ℤ)) →ₗ[ℝ] V.deg (-(d : ℤ)) →ₗ[ℝ] ℝ :=
    hodgeSign (p + 1) d • lefschetzForm V Ls d
  let Bd2 : V.deg (-((d + 2 : ℕ) : ℤ)) →ₗ[ℝ] V.deg (-((d + 2 : ℕ) : ℤ)) →ₗ[ℝ] ℝ :=
    hodgeSign (p + 1) (d + 2) • lefschetzForm V Ls (d + 2)
  have hBd_sym : ∀ a b, Bd a b = Bd b a := fun a b ↦ by
    simp only [Bd, LinearMap.smul_apply, smul_eq_mul, lefschetzForm_symm hHL.1]
  have hBd_nd : ∀ a, (∀ b, Bd a b = 0) → a = 0 := fun a ha ↦ by
    apply lefschetzForm_nondegen hHL d a
    intro b
    have hb := ha b
    simp only [Bd, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hb
    exact hb.resolve_left (hodgeSign_ne_zero (p + 1) d)
  have hBd2_sym : ∀ a b, Bd2 a b = Bd2 b a := fun a b ↦ by
    simp only [Bd2, LinearMap.smul_apply, smul_eq_mul, lefschetzForm_symm hHL.1]
  have hBd2_nd : ∀ a, (∀ b, Bd2 a b = 0) → a = 0 := fun a ha ↦ by
    apply lefschetzForm_nondegen hHL (d + 2) a
    intro b
    have hb := ha b
    simp only [Bd2, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hb
    exact hb.resolve_left (hodgeSign_ne_zero (p + 1) (d + 2))
  have hdecomp := posIndex_orth_decomp Bd hBd_sym hBd_nd
    (primitiveDeg V Ls d) (imageStepDeg hHL.1 d)
    (isCompl_primitiveDeg_imageStepDeg hHL d)
    (fun a ha b hb ↦ by
      simp only [Bd, LinearMap.smul_apply, smul_eq_mul,
        lefschetzForm_orth_primitive_imageStep hHL.1 d ha hb, mul_zero])
  -- Identify `restrictForm Bd (imageStepDeg hHL.1 d)` with `-Bd2` via `Ls`
  let stepMap : V.deg (-((d + 2 : ℕ) : ℤ)) →ₗ[ℝ] imageStepDeg hHL.1 d :=
    LinearMap.rangeRestrict (stepDegMap hHL.1 d)
  have hstep_bij : Function.Bijective stepMap := by
    refine ⟨?_, LinearMap.surjective_rangeRestrict _⟩
    intro a b hab
    apply Subtype.ext; apply sub_eq_zero.mp
    apply hHL.step_injective d (Submodule.sub_mem _ a.2 b.2)
    rw [map_sub]
    have h1 := congrArg (fun z : imageStepDeg hHL.1 d ↦ z.1.1) hab
    exact sub_eq_zero.mpr h1
  let stepEquiv : V.deg (-((d + 2 : ℕ) : ℤ)) ≃ₗ[ℝ] imageStepDeg hHL.1 d :=
    LinearEquiv.ofBijective stepMap hstep_bij
  have hpull : (restrictForm Bd (imageStepDeg hHL.1 d)).compl₁₂
      stepEquiv.toLinearMap stepEquiv.toLinearMap = -Bd2 := by
    ext a b
    simp only [LinearMap.compl₁₂_apply, restrictForm_apply, LinearMap.neg_apply, Bd, Bd2,
      LinearMap.smul_apply, smul_eq_mul, lefschetzForm, LinearMap.coe_mk, AddHom.coe_mk]
    change hodgeSign (p + 1) d * V.pair (Ls a.1) ((Ls ^ d) (Ls b.1)) =
      -(hodgeSign (p + 1) (d + 2) * V.pair a.1 ((Ls ^ (d + 2)) b.1))
    rw [hHL.1.selfAdj, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ,
      hodgeSign_add_two]
    ring
  have hpi_im : posIndex (restrictForm Bd (imageStepDeg hHL.1 d)) =
      Module.finrank ℝ (V.deg (-((d + 2 : ℕ) : ℤ))) -
        Module.finrank ℝ (U.deg (-((d + 1 : ℕ) : ℤ))) := by
    have h1 := posIndex_congr stepEquiv (restrictForm Bd (imageStepDeg hHL.1 d))
    rw [hpull] at h1
    have h2 := posIndex_add_neg Bd2 hBd2_sym hBd2_nd
    have h3 := hpi (d + 2) s hs
    have hdeg_eq : (1 - ((d + 2 : ℕ) : ℤ)) = -((d + 1 : ℕ) : ℤ) := by omega
    rw [hdeg_eq] at h3
    change posIndex Bd2 = Module.finrank ℝ (U.deg (-((d + 1 : ℕ) : ℤ))) at h3
    omega
  have hpi_d : posIndex Bd = Module.finrank ℝ (U.deg (1 - (d : ℤ))) := hpi d s hs
  have hfin_p := finrank_primitiveDeg_add hHL d
  have hfin_v := E.finrank_deg_eq d
  have hpi_prim : posIndex (restrictForm Bd (primitiveDeg V Ls d)) =
      Module.finrank ℝ (primitiveDeg V Ls d) := by
    have hle_im : Module.finrank ℝ (U.deg (-((d + 1 : ℕ) : ℤ))) ≤
        Module.finrank ℝ (V.deg (-((d + 2 : ℕ) : ℤ))) := by
      have h2 := posIndex_add_neg Bd2 hBd2_sym hBd2_nd
      have h3 := hpi (d + 2) s hs
      have hdeg_eq : (1 - ((d + 2 : ℕ) : ℤ)) = -((d + 1 : ℕ) : ℤ) := by omega
      rw [hdeg_eq] at h3
      change posIndex Bd2 = _ at h3
      omega
    omega
  have hprim_nd : ∀ a : primitiveDeg V Ls d,
      (∀ b : primitiveDeg V Ls d, restrictForm Bd (primitiveDeg V Ls d) a b = 0) → a = 0 := by
    intro a ha
    apply Subtype.ext; apply hBd_nd a.1; intro z
    have hz : z ∈ primitiveDeg V Ls d ⊔ imageStepDeg hHL.1 d := by
      rw [(isCompl_primitiveDeg_imageStepDeg hHL d).sup_eq_top]; trivial
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    have h1 : Bd a.1 b₁ = 0 := ha ⟨b₁, hb₁⟩
    rw [h1, zero_add]
    simp only [Bd, LinearMap.smul_apply, smul_eq_mul,
      lefschetzForm_orth_primitive_imageStep hHL.1 d a.2 hb₂, mul_zero]
  have hpos := posDef_of_posIndex_eq_finrank (restrictForm Bd (primitiveDeg V Ls d))
    (fun a b ↦ hBd_sym a.1 b.1) hprim_nd hpi_prim
  exact hpos ⟨x, hxp⟩ (fun h ↦ hxne (congrArg Subtype.val h))

/-! ### Section 4: Split Totally Isotropic Extensions -/

/-- If an exact extension `0 → U(-1) → V → U(1) → 0` admits a degree-`-1` section `J : U → V`
commuting with `L_U, L_V`, then `L_V + s • (j ∘ q)` satisfies Hard Lefschetz for every `s > 0`. -/
theorem hardLefschetz_of_split_extension {p : ℤ}
    (hHLU : IsHardLefschetz U L_U) (hHRU : IsHodgeRiemann U L_U p)
    (hLV : IsLefschetzOp V L_V)
    (J : U.Carrier →ₗ[ℝ] V.Carrier)
    (hJ_deg : ∀ {d u}, u ∈ U.deg d → J u ∈ V.deg (d - 1))
    (hqJ : ∀ u, E.q (J u) = u)
    (hJL : ∀ u, L_V (J u) = J (L_U u)) :
    ∀ s : ℝ, 0 < s → IsHardLefschetz V (L_V + s • E.nilpOp) := by
  intro s hs
  refine ⟨hLV.add (E.nilpOp_isLefschetz.smul s), ?_⟩
  intro d v hv h0
  cases d with
  | zero => simpa using h0
  | succ k =>
    have hpow_J : ∀ m u, (L_V ^ m) (J u) = J ((L_U ^ m) u) := by
      intro m u
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hJL]
    let u₁ : U.Carrier := E.q v
    have hu₁_deg : u₁ ∈ U.deg (-(k : ℤ)) := by
      have h := E.q_deg hv; convert h using 2; omega
    have hdiff_ker : E.q (v - J u₁) = 0 := by rw [map_sub, hqJ, sub_self]
    obtain ⟨u₂, hu₂_eq⟩ := (E.exact (v - J u₁)).mp hdiff_ker
    have hv_eq : v = J u₁ + E.j u₂ := by
      have := sub_add_cancel v (J u₁); rw [← hu₂_eq] at this; rw [← this, add_comm]
    -- Project `u₂` to degree `-(k + 2)`
    let u₂' : U.Carrier := U.comp (-((k + 2 : ℕ) : ℤ)) u₂
    have hu₂'_deg : u₂' ∈ U.deg (-((k + 2 : ℕ) : ℤ)) := U.comp_mem _ u₂
    have hu₂'_eq : E.j u₂' = E.j u₂ := by
      rw [E.j_comp_eq, hu₂_eq]
      have hmem : v - J u₁ ∈ V.deg (-((k + 2 : ℕ) : ℤ) + 1) := by
        have hJ := hJ_deg hu₁_deg
        have hsub : v - J u₁ ∈ V.deg (-((k + 1 : ℕ) : ℤ)) :=
          Submodule.sub_mem _ hv (by convert hJ using 2; omega)
        convert hsub using 2; omega
      exact V.comp_eq_self_of_mem hmem
    have hv_eq' : v = J u₁ + E.j u₂' := by rw [hu₂'_eq]; exact hv_eq
    -- Apply `q` to `h0`: `L_U^{k+1} u₁ = 0`
    have hu₁_prim_eq : (L_U ^ (k + 1)) u₁ = 0 := by
      have h := congrArg E.q h0
      rw [E.q_add_smul_nilpOp_pow, map_zero] at h
      exact h
    -- Expand `0 = (L_V + s N)^{k+1} (J u₁ + j u₂')`
    have hexp : E.j ((L_U ^ (k + 1)) u₂' + (((k + 1 : ℕ) : ℝ) * s) • (L_U ^ k) u₁) = 0 := by
      rw [hv_eq', E.add_smul_nilpOp_pow_succ] at h0
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        map_add, hpow_J, E.pow_j, hu₁_prim_eq, map_zero, zero_add,
        nilpOp, LinearMap.comp_apply, hqJ, E.q_j] at h0
      simpa [map_add, map_smul, add_comm] using h0
    have hsum0 : (L_U ^ (k + 1)) u₂' + (((k + 1 : ℕ) : ℝ) * s) • (L_U ^ k) u₁ = 0 := by
      apply E.j_inj; rw [hexp, map_zero]
    -- Pair `hsum0` with `u₁` to force `u₁ = 0` via `hHRU`
    have hpair0 : (((k + 1 : ℕ) : ℝ) * s) * U.pair u₁ ((L_U ^ k) u₁) = 0 := by
      have h := congrArg (fun z ↦ U.pair u₁ z) hsum0
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at h
      have hterm1 : U.pair u₁ ((L_U ^ (k + 1)) u₂') = 0 := by
        rw [← hHLU.1.pow_selfAdj, hu₁_prim_eq, map_zero, LinearMap.zero_apply]
      rw [hterm1, zero_add] at h
      exact h
    have hks : ((k + 1 : ℕ) : ℝ) * s ≠ 0 := ne_of_gt (mul_pos (by positivity) hs)
    have hp_zero : U.pair u₁ ((L_U ^ k) u₁) = 0 := (mul_eq_zero.mp hpair0).resolve_left hks
    have hu₁_zero : u₁ = 0 := by
      by_contra hne
      have hpos := hHRU k u₁ ⟨hu₁_deg, hu₁_prim_eq⟩ hne
      rw [hp_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    -- Substitute `u₁ = 0` to get `u₂' = 0` via `hHLU`
    rw [hu₁_zero, map_zero, smul_zero, add_zero] at hsum0
    have hu₂'_zero : u₂' = 0 := hHLU.injective_of_le (by omega) hu₂'_deg hsum0
    rw [hv_eq', hu₁_zero, hu₂'_zero, map_zero, map_zero, add_zero]

/-- Hodge–Riemann relations for a split extension for all `s > 0`. -/
theorem hodgeRiemann_of_split_extension {p : ℤ}
    (hHLU : IsHardLefschetz U L_U) (hHRU : IsHodgeRiemann U L_U p)
    (hLV : IsLefschetzOp V L_V)
    (J : U.Carrier →ₗ[ℝ] V.Carrier)
    (hJ_deg : ∀ {d u}, u ∈ U.deg d → J u ∈ V.deg (d - 1))
    (hqJ : ∀ u, E.q (J u) = u)
    (hJL : ∀ u, L_V (J u) = J (L_U u)) :
    ∀ s : ℝ, 0 < s → IsHodgeRiemann V (L_V + s • E.nilpOp) (p + 1) :=
  E.hodgeRiemann_of_extension hHLU hHRU hLV (Set.Ioi 0) isPreconnected_Ioi
    (fun M ↦ ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), le_max_left M 1⟩)
    (fun s hs ↦ E.hardLefschetz_of_split_extension hHLU hHRU hLV J hJ_deg hqJ hJL s hs)

end

end LefschetzExtension

/-! ### Section 5: Orthogonal Direct Summand Inheritance -/

/-- Hard Lefschetz is inherited by any `L`-compatible graded isometric direct summand (up to a
nonzero scaling factor `ε` on the pairing). -/
theorem hardLefschetz_of_summand {U V : GradedPairingSpace}
    {L_U : U.Carrier →ₗ[ℝ] U.Carrier} {L_V : V.Carrier →ₗ[ℝ] V.Carrier}
    (hLU : IsLefschetzOp U L_U) (hHLV : IsHardLefschetz V L_V)
    (ι : U.Carrier →ₗ[ℝ] V.Carrier)
    (hι_inj : Function.Injective ι)
    (hι_deg : ∀ {d u}, u ∈ U.deg d → ι u ∈ V.deg d)
    (hι_comm : ∀ u, L_V (ι u) = ι (L_U u)) :
    IsHardLefschetz U L_U := by
  refine ⟨hLU, fun d u hu h0 ↦ ?_⟩
  have hpow : ∀ k x, (L_V ^ k) (ι x) = ι ((L_U ^ k) x) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hι_comm]
  apply hι_inj
  rw [map_zero]
  apply hHLV.2 d (ι u) (hι_deg hu)
  rw [hpow, h0, map_zero]

/-- Hodge–Riemann is inherited by any `L`-compatible graded isometric direct summand, accounting for
a sign factor `ε = (-1)^k` (`p_V = p_U + 2 * k`). -/
theorem hodgeRiemann_of_summand {U V : GradedPairingSpace}
    {L_U : U.Carrier →ₗ[ℝ] U.Carrier} {L_V : V.Carrier →ₗ[ℝ] V.Carrier}
    {p_U p_V : ℤ} {k : ℤ} (hp : p_V = p_U + 2 * k)
    (hHRV : IsHodgeRiemann V L_V p_V)
    (ι : U.Carrier →ₗ[ℝ] V.Carrier)
    (hι_inj : Function.Injective ι)
    (hι_deg : ∀ {d u}, u ∈ U.deg d → ι u ∈ V.deg d)
    (hι_comm : ∀ u, L_V (ι u) = ι (L_U u))
    (hι_pair : ∀ x y, V.pair (ι x) (ι y) = (-1 : ℝ) ^ k * U.pair x y) :
    IsHodgeRiemann U L_U p_U := by
  have hpow : ∀ m x, (L_V ^ m) (ι x) = ι ((L_U ^ m) x) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hι_comm]
  intro d u hu hne
  have hιu_prim : ι u ∈ primitiveSubspace V L_V d :=
    ⟨hι_deg hu.1, by rw [hpow, hu.2, map_zero]⟩
  have hιu_ne : ι u ≠ 0 := fun h ↦ hne (hι_inj (by rw [h, map_zero]))
  have hpos := hHRV d (ι u) hιu_prim hιu_ne
  rw [hpow, hι_pair, hp, hodgeSign_add_two_mul] at hpos
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  have heq : (-1 : ℝ) ^ k * hodgeSign p_U d * ((-1 : ℝ) ^ k * U.pair u ((L_U ^ d) u)) =
      hodgeSign p_U d * U.pair u ((L_U ^ d) u) := by
    calc (-1 : ℝ) ^ k * hodgeSign p_U d * ((-1 : ℝ) ^ k * U.pair u ((L_U ^ d) u))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (hodgeSign p_U d * U.pair u ((L_U ^ d) u)) := by ring
      _ = hodgeSign p_U d * U.pair u ((L_U ^ d) u) := by rw [hsq, one_mul]
  rwa [heq] at hpos

end

end SoergelHodge
