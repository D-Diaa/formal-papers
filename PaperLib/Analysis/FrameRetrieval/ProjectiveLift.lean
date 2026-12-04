module

public import PaperLib.Analysis.FrameRetrieval.GroupFrame
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic

/-!
# Projective Unitary Representations and Finite Central-Extension Lifts

Projective unitary representations of finite groups on finite-dimensional complex Euclidean spaces
with circle-valued 2-cocycles, their correspondence with normalized projective linear
representations (`TauCeti.IsProjectiveRep`), and their Schur-style lift to ordinary unitary
representations of finite central extensions preserving complex phase retrieval and matrix recovery
for every generating vector.

## Main declarations

- `Representation.ProjectiveUnitaryRep`
- `Representation.ProjectiveUnitaryRep.instCoeFun`
- `Representation.ProjectiveUnitaryRep.ext`
- `Representation.ProjectiveUnitaryRep.map_mul`
- `Representation.ProjectiveUnitaryRep.apply_one`
- `Representation.ProjectiveUnitaryRep.isProjectiveRep`
- `Representation.ProjectiveUnitaryRep.isProjectiveRep_iff`
- `Representation.ProjectiveUnitaryRep.ofIsProjectiveRep`
- `Representation.ProjectiveUnitaryRep.exists_finite_centralExtension_lift`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open PaperLib.InnerProductSpace

namespace Representation

open InnerProductSpace

section ProjectiveUnitary

/-- A *projective unitary representation* of `G` on a complex inner product space `H`: a map
`toFun : G → (H ≃ₗᵢ[ℂ] H)` together with a circle-valued `2`-cocycle `cocycle : G → G → Circle`
satisfying `toFun (x * y) v = (cocycle x y : ℂ) • toFun x (toFun y v)`. -/
structure ProjectiveUnitaryRep (G H : Type*) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The unitary operator assigned to each group element. -/
  toFun : G → (H ≃ₗᵢ[ℂ] H)
  /-- The unimodular scalar cocycle governing composition. -/
  cocycle : G → G → Circle
  /-- Multiplicativity up to the unimodular cocycle. -/
  map_mul' : ∀ x y v, toFun (x * y) v = (cocycle x y : ℂ) • toFun x (toFun y v)

namespace ProjectiveUnitaryRep

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coercion from a projective unitary representation to its underlying operator map. -/
instance instCoeFun : CoeFun (ProjectiveUnitaryRep G H) fun _ ↦ G → (H ≃ₗᵢ[ℂ] H) where
  coe π := π.toFun

@[ext] theorem ext {π₁ π₂ : ProjectiveUnitaryRep G H} (hf : π₁.toFun = π₂.toFun)
    (hc : π₁.cocycle = π₂.cocycle) : π₁ = π₂ := by
  cases π₁; cases π₂; simp only [mk.injEq]; exact ⟨hf, hc⟩

@[simp, grind =] theorem map_mul (π : ProjectiveUnitaryRep G H) (x y : G) (v : H) :
    π (x * y) v = (π.cocycle x y : ℂ) • π x (π y v) := π.map_mul' x y v

/-- Action of the group identity under a projective unitary representation:
`π 1 v = ((π.cocycle 1 1)⁻¹ : ℂ) • v`. -/
theorem apply_one (π : ProjectiveUnitaryRep G H) (v : H) :
    π 1 v = ((π.cocycle 1 1)⁻¹ : ℂ) • v := by
  have h1 := π.map_mul 1 1 v
  rw [one_mul, ← map_smul] at h1
  have h2 : v = (π.cocycle 1 1 : ℂ) • π 1 v := (π 1).injective h1
  conv_rhs => rw [h2]
  rw [smul_smul]
  change π 1 v = (((π.cocycle 1 1 : ℂ))⁻¹ * (π.cocycle 1 1 : ℂ)) • π 1 v
  rw [inv_mul_cancel₀ (π.cocycle 1 1).coe_ne_zero, one_smul]

/-- On a nontrivial complex inner product space, a normalized projective unitary representation
(`π.cocycle 1 1 = 1`) induces a normalized projective linear representation in the sense of
`TauCeti.IsProjectiveRep` with inverse circle factor set
`fun x y ↦ Circle.toUnits (π.cocycle x y)⁻¹`. -/
theorem isProjectiveRep [Nontrivial H] (π : ProjectiveUnitaryRep G H) (h1 : π.cocycle 1 1 = 1) :
    TauCeti.IsProjectiveRep (fun g ↦ (π g).toLinearEquiv)
      (fun x y ↦ Circle.toUnits (π.cocycle x y)⁻¹) := by
  have : FaithfulSMul ℂˣ H := ⟨fun {u₁ u₂} h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv' : ((u₁ : ℂ) - (u₂ : ℂ)) • v = 0 := by
      rw [sub_smul, ← Units.smul_def, ← Units.smul_def, h v, sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hv').resolve_right hv))⟩
  refine TauCeti.IsProjectiveRep.of_map_one_mul_apply ?_ fun x y v ↦ ?_
  · ext v
    simpa [h1] using π.apply_one v
  · change π x (π y v) = ((Circle.toUnits (π.cocycle x y)⁻¹ : ℂˣ) : ℂ) • π (x * y) v
    rw [Circle.toUnits_apply, Units.val_mk0, π.map_mul, smul_smul]
    change π x (π y v) = (((π.cocycle x y : ℂ))⁻¹ * (π.cocycle x y : ℂ)) • π x (π y v)
    rw [inv_mul_cancel₀ (π.cocycle x y).coe_ne_zero, one_smul]

/-- On a nontrivial complex inner product space, `π` induces a normalized `TauCeti.IsProjectiveRep`
with factor set `fun x y ↦ Circle.toUnits (π.cocycle x y)⁻¹` if and only if `π.cocycle 1 1 = 1`. -/
theorem isProjectiveRep_iff [Nontrivial H] (π : ProjectiveUnitaryRep G H) :
    TauCeti.IsProjectiveRep (fun g ↦ (π g).toLinearEquiv)
      (fun x y ↦ Circle.toUnits (π.cocycle x y)⁻¹) ↔ π.cocycle 1 1 = 1 := by
  refine ⟨fun h ↦ ?_, π.isProjectiveRep⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv1 : π 1 v = v := LinearEquiv.congr_fun h.map_one v
  rw [π.apply_one] at hv1
  have hsub : (((π.cocycle 1 1)⁻¹ : ℂ) - 1) • v = 0 := by
    rw [sub_smul, hv1, one_smul, sub_self]
  have hcoe : ((π.cocycle 1 1)⁻¹ : ℂ) = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have hinv : (π.cocycle 1 1)⁻¹ = 1 := Subtype.ext hcoe
  exact inv_eq_one.mp hinv

/-- Construct a normalized `ProjectiveUnitaryRep` from a family of unitary operators
`ρ : G → (H ≃ₗᵢ[ℂ] H)` satisfying `TauCeti.IsProjectiveRep` for a circle-valued factor set `α`. -/
noncomputable def ofIsProjectiveRep (ρ : G → (H ≃ₗᵢ[ℂ] H)) (α : G → G → Circle)
    (hρ : TauCeti.IsProjectiveRep (fun g ↦ (ρ g).toLinearEquiv)
      (fun x y ↦ Circle.toUnits (α x y))) :
    ProjectiveUnitaryRep G H where
  toFun := ρ
  cocycle x y := (α x y)⁻¹
  map_mul' x y v := by
    have hm : ρ x (ρ y v) = (α x y : ℂ) • ρ (x * y) v := by
      simpa [Circle.toUnits_apply] using hρ.mul_apply x y v
    rw [hm, smul_smul]
    change ρ (x * y) v = (((α x y : ℂ))⁻¹ * (α x y : ℂ)) • ρ (x * y) v
    rw [inv_mul_cancel₀ (α x y).coe_ne_zero, one_smul]

@[simp] theorem ofIsProjectiveRep_apply (ρ : G → (H ≃ₗᵢ[ℂ] H)) (α : G → G → Circle)
    (hρ : TauCeti.IsProjectiveRep (fun g ↦ (ρ g).toLinearEquiv)
      (fun x y ↦ Circle.toUnits (α x y))) (g : G) :
    ofIsProjectiveRep ρ α hρ g = ρ g := rfl

@[simp] theorem cocycle_ofIsProjectiveRep (ρ : G → (H ≃ₗᵢ[ℂ] H)) (α : G → G → Circle)
    (hρ : TauCeti.IsProjectiveRep (fun g ↦ (ρ g).toLinearEquiv)
      (fun x y ↦ Circle.toUnits (α x y))) (x y : G) :
    (ofIsProjectiveRep ρ α hρ).cocycle x y = (α x y)⁻¹ := rfl

end ProjectiveUnitaryRep

private lemma doesPhaseRetrieval_of_forall_unimodular {A B H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Φ₁ : A → H} {Φ₂ : B → H}
    (hcov : ∀ b : B, ∃ a : A, ∃ u : ℂ, ‖u‖ = 1 ∧ Φ₂ b = u • Φ₁ a)
    (hPR : DoesPhaseRetrieval ℂ Φ₂) : DoesPhaseRetrieval ℂ Φ₁ := by
  rw [doesPhaseRetrieval_iff] at hPR ⊢; intro f g hfg; refine hPR f g fun b ↦ ?_
  obtain ⟨a, u, hu, hba⟩ := hcov b; simp [hba, inner_smul_left, hu, hfg a]

private lemma doesMatrixRecovery_of_forall_unimodular {A B H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Φ₁ : A → H} {Φ₂ : B → H}
    (hcov : ∀ b : B, ∃ a : A, ∃ u : ℂ, ‖u‖ = 1 ∧ Φ₂ b = u • Φ₁ a)
    (hMR : DoesMatrixRecovery Φ₂) : DoesMatrixRecovery Φ₁ := by
  rw [doesMatrixRecovery_iff] at hMR ⊢; intro T hT; refine hMR T fun b ↦ ?_
  obtain ⟨a, u, _, hba⟩ := hcov b; simp [hba, map_smul, inner_smul_left, inner_smul_right, hT a]

private lemma norm_eq_one_of_pow_eq_one {d : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : ζ ^ d = 1) :
    ‖ζ‖ = 1 := by
  have hpow : ‖ζ‖ ^ d = 1 := by rw [← norm_pow, hζ, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpow.not_lt (pow_lt_one₀ (norm_nonneg _) hlt hd.ne')
  · exact hpow.not_gt (one_lt_pow₀ hgt hd.ne')

private lemma mul_conj_eq_one_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ζ * star ζ = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', hζ]; norm_num

universe u v in
/-- **Finite central-extension lift of a finite-dimensional projective unitary representation**:
every projective unitary representation `π` of a finite group `G` on `EuclideanSpace ℂ X` lifts
to an ordinary unitary representation `π'` of a finite central extension `q : G' →* G` whose
operators differ from `π (q x')` only by unimodular scalars, preserving both `DoesPhaseRetrieval ℂ`
and `DoesMatrixRecovery` for every generating vector `ψ`. -/
theorem ProjectiveUnitaryRep.exists_finite_centralExtension_lift
    {G : Type u} {X : Type v} [Group G] [Finite G] [Fintype X]
    (π : ProjectiveUnitaryRep G (EuclideanSpace ℂ X)) :
    ∃ (G' : Type (max u v)) (_ : Group G') (_ : Fintype G') (q : G' →* G)
      (π' : Representation ℂ G' (EuclideanSpace ℂ X)),
      Function.Surjective q ∧
      q.ker ≤ Subgroup.center G' ∧
      (∀ x' u v, ⟪π' x' u, π' x' v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
      (∀ x' : G', ∃ u : ℂ, ‖u‖ = 1 ∧ π' x' = u • (π (q x')).toLinearMap) ∧
      (∀ ψ : EuclideanSpace ℂ X,
        DoesPhaseRetrieval ℂ (groupFrame π' ψ) ↔ DoesPhaseRetrieval ℂ (fun g ↦ π g ψ)) ∧
      (∀ ψ : EuclideanSpace ℂ X,
        DoesMatrixRecovery (groupFrame π' ψ) ↔ DoesMatrixRecovery (fun g ↦ π g ψ)) := by
  classical
  by_cases hX : IsEmpty X
  · let G' : Type (max u v) := G × Matrix.unitaryGroup X ℂ
    have hsub : Subsingleton (Matrix.unitaryGroup X ℂ) := ⟨fun A B ↦ Subtype.ext <|
      Matrix.ext fun i _ ↦ (hX.false i).elim⟩
    let _ : Fintype G' := Fintype.ofFinite G'
    let q : G' →* G := MonoidHom.fst G (Matrix.unitaryGroup X ℂ)
    let π' : Representation ℂ G' (EuclideanSpace ℂ X) := 1
    refine ⟨G', inferInstance, inferInstance, q, π', fun g ↦ ⟨(g, 1), rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x' hx'
      have hx1 : x' = 1 := Prod.ext hx' (Subsingleton.elim _ _)
      subst hx1; simp
    · intro x' u v
      have hu0 : u = 0 := PiLp.ext fun i ↦ (hX.false i).elim
      have hv0 : v = 0 := PiLp.ext fun i ↦ (hX.false i).elim
      subst hu0; subst hv0; simp
    · intro x'
      exact ⟨1, norm_one, LinearMap.ext fun v ↦ PiLp.ext fun i ↦ (hX.false i).elim⟩
    · intro ψ
      exact ⟨doesPhaseRetrieval_of_forall_unimodular
          (fun x' ↦ ⟨q x', 1, norm_one, PiLp.ext fun i ↦ (hX.false i).elim⟩),
        doesPhaseRetrieval_of_forall_unimodular
          (fun g ↦ ⟨(g, 1), 1, norm_one, PiLp.ext fun i ↦ (hX.false i).elim⟩)⟩
    · intro ψ
      exact ⟨doesMatrixRecovery_of_forall_unimodular
          (fun x' ↦ ⟨q x', 1, norm_one, PiLp.ext fun i ↦ (hX.false i).elim⟩),
        doesMatrixRecovery_of_forall_unimodular
          (fun g ↦ ⟨(g, 1), 1, norm_one, PiLp.ext fun i ↦ (hX.false i).elim⟩)⟩
  · rw [not_isEmpty_iff] at hX
    let d : ℕ := Fintype.card X
    have hd_pos : 0 < d := Fintype.card_pos
    let M : G → Matrix X X ℂ := fun g ↦ Matrix.toEuclideanLin.symm (π g).toLinearMap
    have hM_unit (g : G) : M g ∈ Matrix.unitaryGroup X ℂ :=
      Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mpr fun u v ↦ by simp [M]
    have hM_det_norm (g : G) : ‖(M g).det‖ = 1 := by
      have hdet := (Matrix.det_of_mem_unitary (hM_unit g)).2
      rw [RCLike.star_def, Complex.mul_conj'] at hdet
      have hsq : ‖(M g).det‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hdet)
      nlinarith [norm_nonneg (M g).det]
    let c : G → ℂ := fun g ↦ Complex.exp (((Complex.arg (M g).det / d : ℝ) : ℂ) * Complex.I)
    have hc_norm (g : G) : ‖c g‖ = 1 := by
      simpa [c] using Complex.norm_exp_ofReal_mul_I (Complex.arg (M g).det / d)
    have hc_ne (g : G) : c g ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm g]; exact one_ne_zero)
    have hc_pow (g : G) : c g ^ d = (M g).det := by
      dsimp only [c]; rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (((Complex.arg (M g).det / d : ℝ) : ℂ) * Complex.I) =
          ((Complex.arg (M g).det : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
      rw [harg]; simpa [hM_det_norm g] using Complex.norm_mul_exp_arg_mul_I (M g).det
    let U' : G → Matrix X X ℂ := fun g ↦ (c g)⁻¹ • M g
    have hU'_unit (g : G) : U' g ∈ Matrix.unitaryGroup X ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hMg := Matrix.mem_unitaryGroup_iff.mp (hM_unit g)
      have hcstar := mul_conj_eq_one_of_norm_eq_one (by rw [norm_inv, hc_norm g, inv_one])
      simp only [U', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (star (c g)⁻¹) (c g)⁻¹, hcstar, one_smul]
      simpa [Matrix.star_eq_conjTranspose] using hMg
    have hU'_det (g : G) : (U' g).det = 1 := by
      rw [Matrix.det_smul, inv_pow, hc_pow g]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hM_det_norm g]; exact one_ne_zero))
    have hM_mul (x y : G) : M (x * y) = (π.cocycle x y : ℂ) • (M x * M y) := by
      apply Matrix.toEuclideanLin.injective; ext v i
      simp [M, Matrix.toLpLin_mul_same, π.map_mul]
    have hM_one : 1 = (π.cocycle 1 1 : ℂ) • M 1 := by
      apply Matrix.toEuclideanLin.injective; ext v i
      have hm := (π.map_mul 1 1 v).symm
      rw [one_mul, ← map_smul] at hm
      simpa [M] using (congrArg (· i) ((π 1).injective hm)).symm
    have hM1_eq : M 1 = c 1 • U' 1 := by simp [U', smul_smul, mul_inv_cancel₀ (hc_ne 1)]
    have hU'_one_rel : ∃ ζ₁ : ℂ, ζ₁ ^ d = 1 ∧ (1 : Matrix X X ℂ) = ζ₁ • U' 1 := by
      refine ⟨(π.cocycle 1 1 : ℂ) * c 1, ?_, ?_⟩
      · have hd1 := congrArg Matrix.det hM_one
        rw [Matrix.det_one, hM1_eq, smul_smul, Matrix.det_smul, hU'_det 1, mul_one] at hd1
        exact hd1.symm
      · rw [hM_one, hM1_eq, smul_smul]
    have hU'_mul_rel (x y : G) : ∃ ζ : ℂ, ζ ^ d = 1 ∧ U' x * U' y = ζ • U' (x * y) := by
      let ζ : ℂ := ((π.cocycle x y : ℂ) * c x * c y)⁻¹ * c (x * y)
      have hrel : U' x * U' y = ζ • U' (x * y) := by
        simp only [U', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ζ]
        have hM_inv : M x * M y = (π.cocycle x y : ℂ)⁻¹ • M (x * y) := by
          rw [hM_mul x y, smul_smul, inv_mul_cancel₀ (π.cocycle x y).coe_ne_zero, one_smul]
        rw [hM_inv, smul_smul]; congr 1
        field_simp [(π.cocycle x y).coe_ne_zero, hc_ne x, hc_ne y, hc_ne (x * y)]
      refine ⟨ζ, ?_, hrel⟩
      have hd1 := congrArg Matrix.det hrel
      rw [Matrix.det_mul, hU'_det x, hU'_det y, one_mul, Matrix.det_smul, hU'_det (x * y),
        mul_one] at hd1
      exact hd1.symm
    let Hsub : Subgroup (G × Matrix.unitaryGroup X ℂ) :=
      { carrier := {p | ∃ ζ : ℂ, ζ ^ d = 1 ∧ (p.2 : Matrix X X ℂ) = ζ • U' p.1}
        one_mem' := hU'_one_rel
        mul_mem' := by
          rintro ⟨x, A⟩ ⟨y, B⟩ ⟨ζ₁, hζ₁, hA⟩ ⟨ζ₂, hζ₂, hB⟩
          obtain ⟨ζm, hζm, hmul⟩ := hU'_mul_rel x y
          refine ⟨ζ₁ * ζ₂ * ζm, by simp [mul_pow, hζ₁, hζ₂, hζm], ?_⟩
          change (A : Matrix X X ℂ) * (B : Matrix X X ℂ) = (ζ₁ * ζ₂ * ζm) • U' (x * y)
          rw [hA, hB, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul, mul_assoc]
        inv_mem' := by
          rintro ⟨x, A⟩ ⟨ζ, hζ, hA⟩
          obtain ⟨ζ₁, hζ₁, h1⟩ := hU'_one_rel
          obtain ⟨ζm, hζm, hmul⟩ := hU'_mul_rel x x⁻¹
          have hζm_ne : ζm ≠ 0 := fun h0 ↦ by simp [h0, hd_pos.ne'] at hζm
          have hU'inv : (U' x)⁻¹ = (ζm⁻¹ * ζ₁) • U' x⁻¹ := by
            refine Matrix.inv_eq_right_inv ?_
            rw [Matrix.mul_smul, hmul, smul_smul, mul_inv_cancel, mul_comm (ζm⁻¹ * ζ₁) ζm,
              ← mul_assoc, mul_inv_cancel₀ hζm_ne, one_mul, ← h1]
          have hζ_star : star ζ = ζ⁻¹ := (inv_eq_of_mul_eq_one_left <| by
            rw [mul_comm]
            exact mul_conj_eq_one_of_norm_eq_one (norm_eq_one_of_pow_eq_one hd_pos hζ)).symm
          refine ⟨ζ⁻¹ * (ζm⁻¹ * ζ₁), by simp [mul_pow, inv_pow, hζ, hζm, hζ₁], ?_⟩
          have hU'star : (U' x)ᴴ = (U' x)⁻¹ :=
            (Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp (hU'_unit x))).symm
          change (A : Matrix X X ℂ)ᴴ = (ζ⁻¹ * (ζm⁻¹ * ζ₁)) • U' x⁻¹
          rw [show (A : Matrix X X ℂ) = ζ • U' x from hA, Matrix.conjTranspose_smul,
            show star ζ = ζ⁻¹ from hζ_star, hU'star, hU'inv, smul_smul] }
    have hroots_fin : Set.Finite {ζ : ℂ | ζ ^ d = 1} := by
      have hpoly : (Polynomial.X ^ d - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff d) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hd_pos.ne'] at hc
      refine (Polynomial.finite_setOfPred_isRoot hpoly).subset fun ζ hζ ↦ ?_
      simpa [Polynomial.IsRoot, sub_eq_zero] using hζ
    let _ : Fintype {ζ : ℂ | ζ ^ d = 1} := hroots_fin.fintype
    let _ : Fintype G := Fintype.ofFinite G
    have henc_unit (p : G × {ζ : ℂ | ζ ^ d = 1}) :
        p.2.1 • U' p.1 ∈ Matrix.unitaryGroup X ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hζs := mul_conj_eq_one_of_norm_eq_one (norm_eq_one_of_pow_eq_one hd_pos p.2.2)
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [mul_comm (star p.2.1) p.2.1, hζs, one_smul]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU'_unit p.1)
    let enc : G × {ζ : ℂ | ζ ^ d = 1} → Hsub :=
      fun p ↦ ⟨(p.1, ⟨p.2.1 • U' p.1, henc_unit p⟩), ⟨p.2.1, p.2.2, rfl⟩⟩
    have hH_fin : Finite Hsub := by
      refine Finite.of_surjective enc ?_
      rintro ⟨⟨g, A⟩, ⟨ζ, hζ, hA⟩⟩
      refine ⟨(g, ⟨ζ, hζ⟩), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      exact hA.symm
    let _ : Fintype Hsub := Fintype.ofFinite Hsub
    let q : Hsub →* G := (MonoidHom.fst G (Matrix.unitaryGroup X ℂ)).comp Hsub.subtype
    let π' : Representation ℂ Hsub (EuclideanSpace ℂ X) :=
      { toFun := fun x' ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv x'.1.2).toLinearMap
        map_one' := by ext v; simp [Module.End.one_eq_id]
        map_mul' := fun x' y' ↦ by ext v; simp [Module.End.mul_eq_comp] }
    have hπ'_rel : ∀ x' : Hsub,
        ∃ u : ℂ, ‖u‖ = 1 ∧ π' x' = u • (π (q x')).toLinearMap := by
      rintro ⟨⟨g, A⟩, ⟨ζ, hζ, hA⟩⟩
      refine ⟨ζ * (c g)⁻¹, by
        rw [norm_mul, norm_inv, norm_eq_one_of_pow_eq_one hd_pos hζ, hc_norm g, inv_one, mul_one],
        ?_⟩
      ext v i
      have hA_eq : (A : Matrix X X ℂ) = (ζ * (c g)⁻¹) • M g := by
        rw [show (A : Matrix X X ℂ) = ζ • U' g from hA, show U' g = (c g)⁻¹ • M g from rfl,
          smul_smul]
      have hv_lhs : (π' ⟨(g, A), ⟨ζ, hζ, hA⟩⟩) v =
          Matrix.toEuclideanLin (A : Matrix X X ℂ) v := by
        ext j; simp [π', Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
      have hv_rhs : ((π g).toLinearMap) v = Matrix.toEuclideanLin (M g) v := by simp [M]
      change ((π' ⟨(g, A), ⟨ζ, hζ, hA⟩⟩) v) i = ((ζ * (c g)⁻¹) • (π g).toLinearMap v) i
      rw [hv_lhs, hA_eq, map_smul, hv_rhs]; rfl
    have hcov_l (ψ : EuclideanSpace ℂ X) (x' : Hsub) :
        ∃ g : G, ∃ u : ℂ, ‖u‖ = 1 ∧ groupFrame π' ψ x' = u • π g ψ := by
      obtain ⟨u, hu, hux⟩ := hπ'_rel x'
      exact ⟨q x', u, hu, by simpa [groupFrame_apply] using LinearMap.congr_fun hux ψ⟩
    have hcov_r (ψ : EuclideanSpace ℂ X) (g : G) :
        ∃ x' : Hsub, ∃ u : ℂ, ‖u‖ = 1 ∧ π g ψ = u • groupFrame π' ψ x' := by
      let x' : Hsub := ⟨(g, ⟨U' g, hU'_unit g⟩), ⟨1, one_pow d, (one_smul ℂ (U' g)).symm⟩⟩
      obtain ⟨u, hu, hux⟩ := hπ'_rel x'
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
      refine ⟨x', u⁻¹, by rw [norm_inv, hu, inv_one], ?_⟩
      have hq1 : q x' = g := rfl
      have hfx := LinearMap.congr_fun hux ψ
      rw [hq1] at hfx
      change π g ψ = u⁻¹ • groupFrame π' ψ x'
      rw [groupFrame_apply, hfx, LinearMap.smul_apply, inv_smul_smul₀ hu0]; rfl
    refine ⟨Hsub, inferInstance, inferInstance, q, π', ?_, ?_, ?_, hπ'_rel, ?_, ?_⟩
    · intro g
      exact ⟨⟨(g, ⟨U' g, hU'_unit g⟩), ⟨1, one_pow d, (one_smul ℂ (U' g)).symm⟩⟩, rfl⟩
    · rintro ⟨⟨g, A⟩, ⟨ζ, hζ, hA⟩⟩ hg
      have hg1 : g = 1 := hg; subst hg1
      rw [Subgroup.mem_center_iff]
      rintro ⟨⟨h, B⟩, _⟩
      obtain ⟨ζ₁, _, h1⟩ := hU'_one_rel
      have hζ₁_ne : ζ₁ ≠ 0 := fun h0 ↦ by
        have : (0 : ℂ) = 1 := by simpa [h0] using congrFun (congrFun h1 hX.some) hX.some
        exact zero_ne_one this
      have hU1 : U' 1 = ζ₁⁻¹ • (1 : Matrix X X ℂ) := by
        rw [h1, smul_smul, inv_mul_cancel₀ hζ₁_ne, one_smul]
      have hA_sc : (A : Matrix X X ℂ) = (ζ * ζ₁⁻¹) • (1 : Matrix X X ℂ) := by
        rw [show (A : Matrix X X ℂ) = ζ • U' 1 from hA, hU1, smul_smul]
      refine Subtype.ext (Prod.ext (by simp) (Subtype.ext ?_))
      change (B : Matrix X X ℂ) * (A : Matrix X X ℂ) = (A : Matrix X X ℂ) * (B : Matrix X X ℂ)
      rw [hA_sc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · intro x' u v
      simpa [π'] using (Matrix.UnitaryGroup.toLinearIsometryEquiv x'.1.2).inner_map_map u v
    · exact fun ψ ↦ ⟨doesPhaseRetrieval_of_forall_unimodular (hcov_l ψ),
        doesPhaseRetrieval_of_forall_unimodular (hcov_r ψ)⟩
    · exact fun ψ ↦ ⟨doesMatrixRecovery_of_forall_unimodular (hcov_l ψ),
        doesMatrixRecovery_of_forall_unimodular (hcov_r ψ)⟩

end ProjectiveUnitary

end Representation
