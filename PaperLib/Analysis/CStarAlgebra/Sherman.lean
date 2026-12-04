module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.RCLike.ContinuousMap

/-!
# Sherman's Theorem and Real Self-Adjoint Representations of $C^*$-Algebras

This module establishes Sherman's theorem (1951): if the positive cone $\{a \in A : 0 \le a\}$ of
a (possibly non-unital) complex $C^*$-algebra $A$ is a lattice with respect to the $C^*$-algebra
order, then $A$ is commutative, and hence admits an isometric $\ast$-representation onto a maximal
ideal $\{f \in C(K, \mathbb{C}) : f(k_0) = 0\}$ together with an isometric $\mathbb{R}$-algebra
and lattice isomorphism of `selfAdjoint A` onto $\{f \in C(K, \mathbb{R}) : f(k_0) = 0\}$.

## Main declarations

* `SelfAdjoint.instIsOrderedModuleReal`, `SelfAdjoint.supOfNonneg`,
  `SelfAdjoint.le_supOfNonneg_left`, `SelfAdjoint.le_supOfNonneg_right`,
  `SelfAdjoint.supOfNonneg_le`, `SelfAdjoint.instLatticeOfNonneg`,
  `SelfAdjoint.instLatticeOfNonneg_toPartialOrder`,
  `SelfAdjoint.coe_sup_of_nonneg`: vector lattice structure on `selfAdjoint A` induced by a
  compatible lattice structure on `{a : A // 0 ≤ a}`.
* `TauCeti.unitizationPosExtension`, `TauCeti.unitizationPosExtension_def`,
  `TauCeti.unitizationPosExtension_apply`, `TauCeti.unitizationPosExtension_inr`,
  `TauCeti.unitizationPosExtension_one`,
  `TauCeti.mem_stateSpace_or_eq_zero_of_pullbackFunctional_extremePoints`,
  `TauCeti.exists_smul_eq_of_le_pullbackFunctional_extremePoints`,
  `TauCeti.map_sup_re_of_pullbackFunctional_extremePoints`,
  `TauCeti.map_abs_of_pullbackFunctional_extremePoints`,
  `TauCeti.map_mul_of_pullbackFunctional_extremePoints`: extension of positive functionals to
  `Unitization ℂ A`, extreme-ray domination, lattice homomorphism, and multiplicativity of
  pure-state restrictions.
* `CStarAlgebra.mul_comm_of_lattice_nonneg`,
  `CStarAlgebra.nonUnitalCommCStarAlgebraOfLatticeNonneg`,
  `CStarAlgebra.commCStarAlgebraOfLatticeNonneg`: Sherman's commutativity theorem.
* `CStarAlgebra.unitizationFstCharacter`, `CStarAlgebra.unitizationFstCharacter_def`,
  `CStarAlgebra.unitizationFstCharacter_apply`,
  `CStarAlgebra.exists_compactSpace_starAlgEquiv_isometry`,
  `CStarAlgebra.exists_compactSpace_nonUnitalStarAlgHom_isometry_vanishing`,
  `CStarAlgebra.exists_compactSpace_starRepresentation_of_lattice_nonneg`: commutative
  Gelfand–Naimark and real self-adjoint representation theorems.
* `CStarAlgebra.instLatticeNonnegContinuousMap`,
  `CStarAlgebra.instLatticeNonnegContinuousMap_toPartialOrder`,
  `CStarAlgebra.not_exists_lattice_nonneg_euclidean_end`: commutative inhabitation and
  noncommutative sharpness witnesses.

## Source correspondence

Literature reference: S. Sherman, *Order in operator algebras*, Amer. J. Math. 73 (1951), 227–232.
-/

@[expose] public section

universe u

open Filter Set WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace Topology

/-! ### Section 1: Vector Lattice on `selfAdjoint A` from a Lattice Positive Cone -/

namespace SelfAdjoint

section OrderedModule
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Scalar multiplication by `ℝ` on `selfAdjoint A` is ordered (`PosSMulMono` and
`SMulPosMono`). -/
scoped instance instIsOrderedModuleReal : IsOrderedModule ℝ (selfAdjoint A) where
  smul_le_smul_of_nonneg_left := PosSMulMono.lift (Subtype.val : selfAdjoint A → A) Iff.rfl
    (fun _ _ ↦ rfl) |>.smul_le_smul_of_nonneg_left
  smul_le_smul_of_nonneg_right := SMulPosMono.lift (Subtype.val : selfAdjoint A → A) Iff.rfl
    (fun _ _ ↦ rfl) rfl |>.smul_le_smul_of_nonneg_right

end OrderedModule

open scoped SelfAdjoint

section LatticeOfNonneg
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
private lemma cone_le_iff {instLat : Lattice {a : A // 0 ≤ a}}
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) (p q : {a : A // 0 ≤ a}) :
    @LE.le _ instLat.toLE p q ↔ (p : A) ≤ (q : A) := by
  rw [hlat]; rfl

/-- Explicit join formula on `selfAdjoint A` from a lattice structure on `{a : A // 0 ≤ a}`:
`supOfNonneg x y = ((x + u) ⊔ (y + u)) - u` where `u = x⁻ + y⁻`. -/
noncomputable def supOfNonneg [instLat : Lattice {a : A // 0 ≤ a}]
    (x y : selfAdjoint A) : selfAdjoint A :=
  let u := (x : A)⁻ + (y : A)⁻
  let hx_nn : 0 ≤ (x : A) + u := by
    have h : (x : A) + ((x : A)⁻ + (y : A)⁻) = (x : A)⁺ + (y : A)⁻ := by
      nth_rw 1 [← CFC.posPart_sub_negPart (x : A) (selfAdjoint.isSelfAdjoint (x := x))]; abel
    exact h ▸ add_nonneg (CFC.posPart_nonneg (x : A)) (CFC.negPart_nonneg (y : A))
  let hy_nn : 0 ≤ (y : A) + u := by
    have h : (y : A) + ((x : A)⁻ + (y : A)⁻) = (y : A)⁺ + (x : A)⁻ := by
      nth_rw 1 [← CFC.posPart_sub_negPart (y : A) (selfAdjoint.isSelfAdjoint (x := y))]; abel
    exact h ▸ add_nonneg (CFC.posPart_nonneg (y : A)) (CFC.negPart_nonneg (x : A))
  let xp : {a : A // 0 ≤ a} := ⟨(x : A) + u, hx_nn⟩
  let yp : {a : A // 0 ≤ a} := ⟨(y : A) + u, hy_nn⟩
  ⟨((xp ⊔ yp : {a : A // 0 ≤ a}) : A) - u,
    (xp ⊔ yp).2.isSelfAdjoint.sub
      (add_nonneg (CFC.negPart_nonneg (x : A)) (CFC.negPart_nonneg (y : A))).isSelfAdjoint⟩

/-- Left upper bound for `SelfAdjoint.supOfNonneg`. -/
theorem le_supOfNonneg_left [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) (x y : selfAdjoint A) :
    x ≤ supOfNonneg x y := by
  change (x : A) ≤ ((supOfNonneg x y : selfAdjoint A) : A)
  dsimp only [supOfNonneg]
  rw [le_sub_iff_add_le]
  exact (cone_le_iff hlat _ _).mp
    (@le_sup_left _ instLat.toSemilatticeSup ⟨(x : A) + ((x : A)⁻ + (y : A)⁻), _⟩
      ⟨(y : A) + ((x : A)⁻ + (y : A)⁻), _⟩)

/-- Right upper bound for `SelfAdjoint.supOfNonneg`. -/
theorem le_supOfNonneg_right [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) (x y : selfAdjoint A) :
    y ≤ supOfNonneg x y := by
  change (y : A) ≤ ((supOfNonneg x y : selfAdjoint A) : A)
  dsimp only [supOfNonneg]
  rw [le_sub_iff_add_le]
  exact (cone_le_iff hlat _ _).mp
    (@le_sup_right _ instLat.toSemilatticeSup ⟨(x : A) + ((x : A)⁻ + (y : A)⁻), _⟩
      ⟨(y : A) + ((x : A)⁻ + (y : A)⁻), _⟩)

/-- Least upper bound property for `SelfAdjoint.supOfNonneg`. -/
theorem supOfNonneg_le [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) {x y z : selfAdjoint A}
    (hxz : x ≤ z) (hyz : y ≤ z) : supOfNonneg x y ≤ z := by
  let u := (x : A)⁻ + (y : A)⁻
  have hzx_u : (x : A) + u ≤ (z : A) + u := by
    change (x : A) ≤ (z : A) at hxz; gcongr
  have hzy_u : (y : A) + u ≤ (z : A) + u := by
    change (y : A) ≤ (z : A) at hyz; gcongr
  have hx_nn : 0 ≤ (x : A) + u := by
    have h : (x : A) + ((x : A)⁻ + (y : A)⁻) = (x : A)⁺ + (y : A)⁻ := by
      nth_rw 1 [← CFC.posPart_sub_negPart (x : A) (selfAdjoint.isSelfAdjoint (x := x))]; abel
    exact h ▸ add_nonneg (CFC.posPart_nonneg (x : A)) (CFC.negPart_nonneg (y : A))
  have hz_nn : 0 ≤ (z : A) + u := hx_nn.trans hzx_u
  change ((supOfNonneg x y : selfAdjoint A) : A) ≤ (z : A)
  dsimp only [supOfNonneg]
  rw [sub_le_iff_le_add]
  exact (cone_le_iff hlat _ _).mp <|
    @sup_le _ instLat.toSemilatticeSup ⟨(x : A) + u, _⟩ ⟨(y : A) + u, _⟩ ⟨(z : A) + u, hz_nn⟩
      ((cone_le_iff hlat _ _).mpr hzx_u) ((cone_le_iff hlat _ _).mpr hzy_u)

/-- A compatible `Lattice` structure on the positive cone `{a : A // 0 ≤ a}` extends the
canonical partial order on `selfAdjoint A` to a lattice structure
(`x ⊔ y := ((x + u) ⊔ (y + u)) - u` for `u = x⁻ + y⁻`, `x ⊓ y := -((-x) ⊔ (-y))`). -/
@[instance_reducible]
noncomputable def instLatticeOfNonneg [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) : Lattice (selfAdjoint A) where
  toPartialOrder := inferInstance
  sup := supOfNonneg
  le_sup_left x y := le_supOfNonneg_left hlat x y
  le_sup_right x y := le_supOfNonneg_right hlat x y
  sup_le _ _ _ hxz hyz := supOfNonneg_le hlat hxz hyz
  inf x y := -supOfNonneg (-x) (-y)
  inf_le_left x y := neg_le.mp (le_supOfNonneg_left hlat (-x) (-y))
  inf_le_right x y := neg_le.mp (le_supOfNonneg_right hlat (-x) (-y))
  le_inf _ _ _ hzx hzy := le_neg.mp (supOfNonneg_le hlat (neg_le_neg hzx) (neg_le_neg hzy))

/-- The underlying partial order of `SelfAdjoint.instLatticeOfNonneg` coincides definitionally with
the canonical subtype partial order on `selfAdjoint A`. -/
theorem instLatticeOfNonneg_toPartialOrder [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) :
    (instLatticeOfNonneg hlat).toPartialOrder = (inferInstance : PartialOrder (selfAdjoint A)) :=
  rfl

/-- Explicit coercion of the join in `SelfAdjoint.instLatticeOfNonneg` when both arguments are
nonnegative. -/
theorem coe_sup_of_nonneg [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) {x y : selfAdjoint A}
    (hx : 0 ≤ (x : A)) (hy : 0 ≤ (y : A)) :
    (let _ := instLatticeOfNonneg hlat; ((x ⊔ y : selfAdjoint A) : A)) =
      ((⟨(x : A), hx⟩ ⊔ ⟨(y : A), hy⟩ : {a : A // 0 ≤ a}) : A) := by
  let _ := instLatticeOfNonneg hlat
  have hu : (x : A)⁻ + (y : A)⁻ = 0 := by
    rw [(CFC.negPart_eq_zero_iff (x : A) (selfAdjoint.isSelfAdjoint (x := x))).mpr hx,
      (CFC.negPart_eq_zero_iff (y : A) (selfAdjoint.isSelfAdjoint (x := y))).mpr hy, add_zero]
  change ((supOfNonneg x y : selfAdjoint A) : A) =
    ((⟨(x : A), hx⟩ ⊔ ⟨(y : A), hy⟩ : {a : A // 0 ≤ a}) : A)
  dsimp only [supOfNonneg]
  simp only [hu, add_zero, sub_zero]

end LatticeOfNonneg

end SelfAdjoint

open scoped SelfAdjoint

/-! ### Section 2: Unitization Extension, Extreme Rays, and Pure-State Multiplicativity -/

namespace TauCeti

private noncomputable def unitizationFstPos (A : Type*) [NonUnitalCStarAlgebra A] :
    A⁺¹ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun z := z.fst
      map_add' _ _ := Unitization.fst_add _ _
      map_smul' _ _ := rfl }
    fun z hz ↦ by
      let f : A⁺¹ →⋆ₐ[ℂ] ℂ :=
        { toFun z := z.fst
          map_one' := Unitization.fst_one
          map_mul' := Unitization.fst_mul
          map_zero' := Unitization.fst_zero
          map_add' := Unitization.fst_add
          commutes' r := by simp [Unitization.algebraMap_eq_inl]
          map_star' := Unitization.fst_star }
      exact OrderHomClass.mono f hz

private lemma unitizationFstPos_apply {A : Type*} [NonUnitalCStarAlgebra A] (z : A⁺¹) :
    unitizationFstPos A z = z.fst := rfl

section UnitizationExtension
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma tendsto_star_mul_self_approximateUnit (η : A →ₚ[ℂ] ℂ) :
    Tendsto (fun e : A ↦ η (star e * e)) (CStarAlgebra.approximateUnit A)
      (𝓝 (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ)) := by
  let ηP : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass η
  let M : ℝ := ‖(ηP : A →L[ℂ] ℂ)‖
  have hl := CStarAlgebra.increasingApproximateUnit A
  have hη_lim : Tendsto (fun e : A ↦ η e) (CStarAlgebra.approximateUnit A) (𝓝 (M : ℂ)) := by
    simpa [ηP, M] using ηP.tendsto_nhds_opNorm hl
  rcases eq_or_lt_of_le (norm_nonneg (ηP : A →L[ℂ] ℂ)) with hM0 | hMpos
  · have hzero : (ηP : A →L[ℂ] ℂ) = 0 := norm_eq_zero.mp hM0.symm
    have hη0 : ∀ a : A, η a = 0 := fun a ↦ by simpa [ηP] using congr($hzero a)
    have hfun : (fun e : A ↦ η (star e * e)) = fun _ ↦ 0 := funext fun e ↦ hη0 _
    rw [hfun, ← hM0, Complex.ofReal_zero]
    exact tendsto_const_nhds
  · have hre_lim : Tendsto (fun e : A ↦ (η (star e * e)).re)
        (CStarAlgebra.approximateUnit A) (𝓝 M) := by
      have hlow : Tendsto (fun e : A ↦ ‖η e‖ ^ 2 / M)
          (CStarAlgebra.approximateUnit A) (𝓝 M) := by
        have hlim : Tendsto (fun e : A ↦ ‖η e‖ ^ 2 / M)
            (CStarAlgebra.approximateUnit A) (𝓝 (‖(M : ℂ)‖ ^ 2 / M)) :=
          ((hη_lim.norm.pow 2).div_const M)
        have hval : ‖(M : ℂ)‖ ^ 2 / M = M := by
          rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le, sq,
            mul_div_cancel_right₀ _ hMpos.ne']
        rw [hval] at hlim
        exact hlim
      have hhigh : Tendsto (fun e : A ↦ (η e).re) (CStarAlgebra.approximateUnit A) (𝓝 M) :=
        (Complex.continuous_re.tendsto (M : ℂ)).comp hη_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards with e
        have hcs : ‖η e‖ ^ 2 ≤ M * ‖η (star e * e)‖ := ηP.norm_map_sq_le_opNorm_mul e
        have hnn : 0 ≤ η (star e * e) := η.map_nonneg (star_mul_self_nonneg e)
        have hnorm_re : ‖η (star e * e)‖ = (η (star e * e)).re := by
          have h := Complex.eq_coe_norm_of_nonneg hnn
          simpa using (congrArg Complex.re h).symm
        rw [hnorm_re] at hcs
        exact (div_le_iff₀' hMpos).mpr hcs
      · filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
        have hle : star e * e ≤ e := by
          simpa [he0.star_eq] using CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one he0 he1
        have hηle : η (star e * e) ≤ η e := OrderHomClass.mono η hle
        have hre : 0 ≤ (η e - η (star e * e)).re :=
          (Complex.nonneg_iff.mp (sub_nonneg.mpr hηle)).1
        rw [Complex.sub_re] at hre
        linarith
    have him_ev : ∀ᶠ e : A in CStarAlgebra.approximateUnit A, (η (star e * e)).im = 0 := by
      filter_upwards with e
      exact (Complex.nonneg_iff.mp (η.map_nonneg (star_mul_self_nonneg e))).2.symm
    have hcomp : Tendsto (fun e : A ↦ ((η (star e * e)).re : ℂ))
        (CStarAlgebra.approximateUnit A) (𝓝 (M : ℂ)) :=
      (Complex.continuous_ofReal.tendsto M).comp hre_lim
    refine hcomp.congr' ?_
    filter_upwards [him_ev] with e he
    exact Complex.ext rfl he.symm

private lemma unitizationExt_nonneg (η : A →ₚ[ℂ] ℂ) {z : A⁺¹} (hz : 0 ≤ z) :
    0 ≤ (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * z.fst + η z.snd := by
  let extLM : A⁺¹ →ₗ[ℂ] ℂ :=
    { toFun w := (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * w.fst + η w.snd
      map_add' x y := by simp only [Unitization.fst_add, Unitization.snd_add, map_add]; ring
      map_smul' c x := by
        simp only [Unitization.fst_smul, Unitization.snd_smul, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  change 0 ≤ extLM z
  rw [StarOrderedRing.nonneg_iff] at hz
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    set c : ℂ := w.fst
    set a : A := w.snd
    have hval : extLM (star w * w) =
        (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * (star c * c) +
          star c * η a + c * η (star a) + η (star a * a) := by
      simp only [extLM, LinearMap.coe_mk, AddHom.coe_mk, Unitization.fst_mul,
        Unitization.fst_star, Unitization.snd_mul, Unitization.snd_star, map_add, map_smul,
        smul_eq_mul, c, a]
      ring
    have hl := CStarAlgebra.increasingApproximateUnit A
    have hlim_sa : Tendsto (fun e : A ↦ η (star e * a)) (CStarAlgebra.approximateUnit A)
        (𝓝 (η a)) := by
      have hmul : Tendsto (fun e : A ↦ star e * a) (CStarAlgebra.approximateUnit A) (𝓝 a) :=
        (hl.tendsto_mul_right a).congr'
          (hl.eventually_star_eq.mp (.of_forall fun e he ↦ by dsimp; rw [he]))
      exact (map_continuous η).continuousAt.tendsto.comp hmul
    have hlim_as : Tendsto (fun e : A ↦ η (star a * e)) (CStarAlgebra.approximateUnit A)
        (𝓝 (η (star a))) :=
      (map_continuous η).continuousAt.tendsto.comp (hl.tendsto_mul_left (star a))
    have hlim : Tendsto (fun e : A ↦ η (star (c • e + a) * (c • e + a)))
        (CStarAlgebra.approximateUnit A) (𝓝 (extLM (star w * w))) := by
      have hform : ∀ e : A, η (star (c • e + a) * (c • e + a)) =
          η (star e * e) * (star c * c) + star c * η (star e * a) +
            c * η (star a * e) + η (star a * a) := fun e ↦ by
        have hmul : star (c • e + a) * (c • e + a) =
            (star c * c) • (star e * e) + star c • (star e * a) +
              c • (star a * e) + star a * a := by
          simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            smul_add, smul_smul]
          rw [mul_comm c (star c)]
          abel
        rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul]
        ring
      simp_rw [hform]
      have htot : Tendsto (fun e : A ↦ η (star e * e) * (star c * c) + star c * η (star e * a) +
          c * η (star a * e) + η (star a * a)) (CStarAlgebra.approximateUnit A)
          (𝓝 ((‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * (star c * c) +
            star c * η a + c * η (star a) + η (star a * a))) :=
        (((tendsto_star_mul_self_approximateUnit η).mul_const (star c * c)).add
          (tendsto_const_nhds.mul hlim_sa)).add (tendsto_const_nhds.mul hlim_as)
          |>.add tendsto_const_nhds
      simpa [hval] using htot
    have hclosed : IsClosed {z : ℂ | 0 ≤ z} := by
      have heq : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z; simp [Complex.nonneg_iff, eq_comm]
      rw [heq]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    exact hclosed.mem_of_tendsto hlim (.of_forall fun e ↦ η.map_nonneg (star_mul_self_nonneg _))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_nonneg hx hy

/-- Canonical positive extension of `η : A →ₚ[ℂ] ℂ` to the minimal unitization `A⁺¹` given by
`η₁ (λ, a) = ‖η‖ * λ + η a`. -/
noncomputable def unitizationPosExtension (η : A →ₚ[ℂ] ℂ) : A⁺¹ →ₚ[ℂ] ℂ where
  toFun z := (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * z.fst + η z.snd
  map_add' x y := by simp only [Unitization.fst_add, Unitization.snd_add, map_add]; ring
  map_smul' c x := by
    simp only [Unitization.fst_smul, Unitization.snd_smul, map_smul, smul_eq_mul,
      RingHom.id_apply]
    ring
  monotone' x y hxy := by
    rw [← sub_nonneg] at hxy ⊢
    have hsub : (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * y.fst + η y.snd -
        ((‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * x.fst + η x.snd) =
        (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * (y - x).fst +
          η (y - x).snd := by
      simp only [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, Unitization.snd_add,
        Unitization.snd_neg, map_add, map_neg]
      ring
    rw [hsub]
    exact unitizationExt_nonneg η hxy

/-- Definitional unfolding of `TauCeti.unitizationPosExtension`. -/
theorem unitizationPosExtension_def (η : A →ₚ[ℂ] ℂ) :
    (unitizationPosExtension η : A⁺¹ → ℂ) =
      fun z ↦ (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * z.fst + η z.snd :=
  rfl

/-- Pointwise evaluation formula for `TauCeti.unitizationPosExtension`. -/
@[simp, grind =]
theorem unitizationPosExtension_apply (η : A →ₚ[ℂ] ℂ) (z : A⁺¹) :
    unitizationPosExtension η z =
      (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) * z.fst + η z.snd :=
  rfl

/-- `TauCeti.unitizationPosExtension η` extends `η` on `A ↪ A⁺¹`. -/
theorem unitizationPosExtension_inr (η : A →ₚ[ℂ] ℂ) (a : A) :
    unitizationPosExtension η (a : A⁺¹) = η a := by
  simp

/-- `TauCeti.unitizationPosExtension η` takes the value `‖η‖` at `1 : A⁺¹`. -/
theorem unitizationPosExtension_one (η : A →ₚ[ℂ] ℂ) :
    unitizationPosExtension η 1 = (‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖ : ℂ) := by
  simp

private lemma weakDual_real_smul_apply {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℂ E] (r : ℝ) (ψ : WeakDual ℂ E) (x : E) : (r • ψ) x = (r : ℂ) * ψ x := by
  change r • ψ x = (r : ℂ) * ψ x
  exact Complex.real_smul

omit [PartialOrder A] [StarOrderedRing A] in
private lemma unitization_apply_eq_fst_add {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ stateSpace A⁺¹)
    (z : A⁺¹) : φ₁ z = z.fst + φ₁ (z.snd : A⁺¹) := by
  have hz_eq : z = z.fst • (1 : A⁺¹) + (z.snd : A⁺¹) := by
    apply Unitization.ext <;> simp
  conv_lhs => rw [hz_eq]
  change (toStrongDual φ₁) (z.fst • (1 : A⁺¹) + (z.snd : A⁺¹)) = _
  rw [map_add, map_smul, smul_eq_mul, toStrongDual_apply, map_one_of_mem_stateSpace hφ₁, mul_one]
  rfl

/-- The restriction `φ` of a pure state `φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹)` to `A` is either
`0` or a state in `stateSpace A`. -/
theorem mem_stateSpace_or_eq_zero_of_pullbackFunctional_extremePoints
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹)) :
    let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
    φ = 0 ∨ φ ∈ stateSpace A := by
  intro φ
  have hφ_pos : ∀ a : A, 0 ≤ a → 0 ≤ φ a := fun a ha ↦ by
    rw [pullbackFunctional_apply]
    exact map_nonneg_of_mem_stateSpace hφ₁.1 (Unitization.inr_nonneg_iff.mpr ha)
  have hφ_norm_le : ‖toStrongDual φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun a ↦ by simpa [φ, one_mul, Unitization.norm_inr] using
      norm_apply_le_of_mem_stateSpace hφ₁.1 (a : A⁺¹)
  let η : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (toStrongDual φ).toLinearMap fun _ ha ↦ hφ_pos _ ha
  let M : ℝ := ‖(PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ)‖
  have hM_eq : M = ‖toStrongDual φ‖ := by
    have heq : (PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ) = toStrongDual φ := by
      ext a; rfl
    simp [M, heq]
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hM_le : M ≤ 1 := hM_eq ▸ hφ_norm_le
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hMpos
  · left
    have h0 : (PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ) = 0 :=
      norm_eq_zero.mp hM0.symm
    exact DFunLike.ext _ _ fun a ↦ congr($h0 a)
  · rcases eq_or_lt_of_le hM_le with hM1 | hMlt
    · right
      exact mem_stateSpace_iff.mpr ⟨hφ_pos, hM_eq.symm.trans hM1⟩
    · exfalso
      let α₁ : WeakDual ℂ A⁺¹ := (M⁻¹ : ℝ) • (unitizationPosExtension η).toWeakDual
      let β₁ : WeakDual ℂ A⁺¹ := (unitizationFstPos A).toWeakDual
      have hα₁ : α₁ ∈ stateSpace A⁺¹ := by
        rw [mem_stateSpace_iff_map_one]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [weakDual_real_smul_apply]
          exact mul_nonneg (by positivity) ((unitizationPosExtension η).map_nonneg hz)
        · rw [weakDual_real_smul_apply, PositiveLinearMap.toWeakDual_apply,
            unitizationPosExtension_one]
          norm_cast
          exact inv_mul_cancel₀ hMpos.ne'
      have hβ₁ : β₁ ∈ stateSpace A⁺¹ := by
        rw [mem_stateSpace_iff_map_one]
        refine ⟨fun z hz ↦ (unitizationFstPos A).map_nonneg hz, ?_⟩
        simp [β₁, unitizationFstPos_apply]
      have hcomb : M • α₁ + (1 - M) • β₁ = φ₁ := by
        refine DFunLike.ext _ _ fun z ↦ ?_
        have hLHS : (M • α₁ + (1 - M) • β₁) z =
            (M : ℂ) * ((M⁻¹ : ℂ) * ((M : ℂ) * z.fst + η z.snd)) +
              ((1 - M : ℝ) : ℂ) * z.fst := by
          change (M • α₁) z + ((1 - M) • β₁) z = _
          rw [weakDual_real_smul_apply, weakDual_real_smul_apply, weakDual_real_smul_apply]
          simp only [β₁, PositiveLinearMap.toWeakDual_apply, unitizationPosExtension_apply,
            unitizationFstPos_apply, M, Complex.ofReal_inv]
        rw [hLHS, unitization_apply_eq_fst_add hφ₁.1 z]
        have hm1 : (M : ℂ) * (M⁻¹ : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hMpos.ne'
        rw [← mul_assoc, hm1, one_mul, Complex.ofReal_sub, Complex.ofReal_one]
        change (M : ℂ) * z.fst + η z.snd + (1 - (M : ℂ)) * z.fst = z.fst + φ₁ (z.snd : A⁺¹)
        have hη_snd : η z.snd = φ₁ (z.snd : A⁺¹) :=
          pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ z.snd
        rw [hη_snd]
        ring
      have hαeq : α₁ = φ₁ := hφ₁.2 hα₁ hβ₁ ⟨M, 1 - M, hMpos, sub_pos.mpr hMlt, by ring, hcomb⟩
      have hφ_zero : ∀ a : A, φ a = 0 := fun a ↦ by
        have hval := congrArg (fun ψ : WeakDual ℂ A⁺¹ ↦ ψ (a : A⁺¹)) hαeq
        have hval' : ((M⁻¹ : ℝ) : ℂ) * η a = η a := by
          change α₁ (a : A⁺¹) = φ₁ (a : A⁺¹) at hval
          have hφ_eq : φ₁ (a : A⁺¹) = η a :=
            (pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ a).symm
          rw [hφ_eq] at hval
          simpa [α₁, weakDual_real_smul_apply] using hval
        have hsub : (((M⁻¹ - 1 : ℝ) : ℂ)) * η a = 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, sub_eq_zero]
          exact hval'
        have hne : ((M⁻¹ - 1 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero, sub_ne_zero]
          intro heq
          have : M = 1 := by
            have h1 := congrArg Inv.inv heq
            rw [inv_inv, inv_one] at h1
            exact h1
          linarith
        exact (mul_eq_zero.mp hsub).resolve_left hne
      have hzero : (PositiveContinuousLinearMap.ofClass η : A →L[ℂ] ℂ) = 0 := by
        ext a; exact hφ_zero a
      have : M = 0 := by simp [M, hzero]
      linarith

/-- **Extreme-ray property** for nonzero restrictions of pure states on `A⁺¹`: any positive linear
functional `ψ : A →ₚ[ℂ] ℂ` dominated by `φ` (`ψ ≤ φ`) is a scalar multiple `r • φ` with
`0 ≤ r ≤ 1`. -/
theorem exists_smul_eq_of_le_pullbackFunctional_extremePoints
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0)
    {ψ : A →ₚ[ℂ] ℂ}
    (hψ : ∀ a : A, 0 ≤ a →
      ψ a ≤ pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ a) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ a : A,
      ψ a = (r : ℂ) * pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ a := by
  let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  have hφ_state : φ ∈ stateSpace A :=
    (mem_stateSpace_or_eq_zero_of_pullbackFunctional_extremePoints hφ₁).resolve_left hφ0
  let φ_pos : A →ₚ[ℂ] ℂ := stateToPositiveLinearMap φ hφ_state
  let χ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (φ_pos.toLinearMap - ψ.toLinearMap) fun a ha ↦
    sub_nonneg.mpr (hψ a ha)
  let r : ℝ := ‖(PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ)‖
  let s : ℝ := ‖(PositiveContinuousLinearMap.ofClass χ : A →L[ℂ] ℂ)‖
  have hχ_lim : Tendsto (fun e : A ↦ χ e) (CStarAlgebra.approximateUnit A) (𝓝 (s : ℂ)) := by
    simpa [s] using (PositiveContinuousLinearMap.ofClass χ).tendsto_nhds_opNorm
      (CStarAlgebra.increasingApproximateUnit A)
  have hψ_lim : Tendsto (fun e : A ↦ ψ e) (CStarAlgebra.approximateUnit A) (𝓝 (r : ℂ)) := by
    simpa [r] using (PositiveContinuousLinearMap.ofClass ψ).tendsto_nhds_opNorm
      (CStarAlgebra.increasingApproximateUnit A)
  have hφ_lim : Tendsto (fun e : A ↦ φ e) (CStarAlgebra.approximateUnit A) (𝓝 (1 : ℂ)) := by
    simpa [norm_toStrongDual_of_mem_stateSpace hφ_state] using
      tendsto_approximateUnit_norm_of_map_nonneg
        (fun _ ha ↦ map_nonneg_of_mem_stateSpace hφ_state ha)
  have hsub_lim : Tendsto (fun e : A ↦ χ e) (CStarAlgebra.approximateUnit A)
      (𝓝 ((1 - r : ℝ) : ℂ)) := by
    have heq : (fun e : A ↦ χ e) = fun e : A ↦ φ e - ψ e := funext fun e ↦ rfl
    rw [heq, Complex.ofReal_sub, Complex.ofReal_one]
    exact hφ_lim.sub hψ_lim
  have hs_eq : s = 1 - r := Complex.ofReal_injective <| tendsto_nhds_unique hχ_lim hsub_lim
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hs_nonneg : 0 ≤ s := norm_nonneg _
  have hr_le : r ≤ 1 := by linarith
  refine ⟨r, hr_nonneg, hr_le, fun a ↦ ?_⟩
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
  · have hψ0 : (PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ) = 0 :=
      norm_eq_zero.mp hr0.symm
    have hψa : ψ a = 0 := congr($hψ0 a)
    simp [← hr0, hψa]
  · rcases eq_or_lt_of_le hr_le with hr1 | hrlt
    · have hs0 : s = 0 := by linarith
      have hχ0 : (PositiveContinuousLinearMap.ofClass χ : A →L[ℂ] ℂ) = 0 := norm_eq_zero.mp hs0
      have hsub0 : φ a - ψ a = 0 := congr($hχ0 a)
      rw [hr1, Complex.ofReal_one, one_mul]
      exact (sub_eq_zero.mp hsub0).symm
    · let α₁ : WeakDual ℂ A⁺¹ := (r⁻¹ : ℝ) • (unitizationPosExtension ψ).toWeakDual
      let β₁ : WeakDual ℂ A⁺¹ := (s⁻¹ : ℝ) • (unitizationPosExtension χ).toWeakDual
      have hspos : 0 < s := by linarith
      have hα₁ : α₁ ∈ stateSpace A⁺¹ := by
        rw [mem_stateSpace_iff_map_one]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [weakDual_real_smul_apply]
          exact mul_nonneg (by positivity) ((unitizationPosExtension ψ).map_nonneg hz)
        · rw [weakDual_real_smul_apply, PositiveLinearMap.toWeakDual_apply,
            unitizationPosExtension_one]
          norm_cast
          exact inv_mul_cancel₀ hrpos.ne'
      have hβ₁ : β₁ ∈ stateSpace A⁺¹ := by
        rw [mem_stateSpace_iff_map_one]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [weakDual_real_smul_apply]
          exact mul_nonneg (by positivity) ((unitizationPosExtension χ).map_nonneg hz)
        · rw [weakDual_real_smul_apply, PositiveLinearMap.toWeakDual_apply,
            unitizationPosExtension_one]
          norm_cast
          exact inv_mul_cancel₀ hspos.ne'
      have hcomb : r • α₁ + s • β₁ = φ₁ := by
        refine DFunLike.ext _ _ fun z ↦ ?_
        have hLHS : (r • α₁ + s • β₁) z =
            (r : ℂ) * ((r⁻¹ : ℂ) * ((r : ℂ) * z.fst + ψ z.snd)) +
              (s : ℂ) * ((s⁻¹ : ℂ) * ((s : ℂ) * z.fst + χ z.snd)) := by
          change (r • α₁) z + (s • β₁) z = _
          rw [weakDual_real_smul_apply, weakDual_real_smul_apply, weakDual_real_smul_apply,
            weakDual_real_smul_apply]
          simp only [PositiveLinearMap.toWeakDual_apply, unitizationPosExtension_apply, r, s,
            Complex.ofReal_inv]
        rw [hLHS, unitization_apply_eq_fst_add hφ₁.1 z]
        have hm1 : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hrpos.ne'
        have hm2 : (s : ℂ) * (s⁻¹ : ℂ) = 1 := by norm_cast; exact mul_inv_cancel₀ hspos.ne'
        rw [← mul_assoc, hm1, one_mul, ← mul_assoc, hm2, one_mul]
        have hsum_rs : (r : ℂ) + (s : ℂ) = 1 := by norm_cast; linarith
        have hχ_snd : χ z.snd = φ z.snd - ψ z.snd := rfl
        have hφ_snd : φ z.snd = φ₁ (z.snd : A⁺¹) :=
          pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ z.snd
        rw [hχ_snd, hφ_snd]
        calc (r : ℂ) * z.fst + ψ z.snd + ((s : ℂ) * z.fst + (φ₁ (z.snd : A⁺¹) - ψ z.snd))
            = ((r : ℂ) + (s : ℂ)) * z.fst + φ₁ (z.snd : A⁺¹) := by ring
          _ = z.fst + φ₁ (z.snd : A⁺¹) := by rw [hsum_rs, one_mul]
      have hαeq : α₁ = φ₁ := hφ₁.2 hα₁ hβ₁ ⟨r, s, hrpos, hspos, by linarith, hcomb⟩
      have hval := congrArg (fun ξ : WeakDual ℂ A⁺¹ ↦ ξ (a : A⁺¹)) hαeq
      have hval' : ((r⁻¹ : ℝ) : ℂ) * ψ a = φ a := by
        simpa [α₁, weakDual_real_smul_apply, φ] using hval
      calc ψ a = (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ψ a) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne', Complex.ofReal_one,
              one_mul]
        _ = (r : ℂ) * φ a := by rw [hval']

end UnitizationExtension

section LatticeHomomorphismAndGNS
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma add_inf_le_inf_add_inf {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {a b c : G} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) := by
  rw [add_inf, inf_add, inf_add]
  refine le_inf (le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_right hb)))
    (le_inf (inf_le_right.trans (le_add_of_nonneg_left ha))
      (inf_le_right.trans (le_add_of_nonneg_right hc)))

private lemma inf_add_le_inf_add_inf {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {v a b : G} (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    v ⊓ (a + b) ≤ (v ⊓ a) + (v ⊓ b) := by
  rw [inf_comm v (a + b), inf_comm v a, inf_comm v b]
  exact add_inf_le_inf_add_inf ha hb hv

private lemma inf_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {v u : G} (hv : 0 ≤ v) (hu : 0 ≤ u) (hvu : v ⊓ u = 0) (n : ℕ) :
    v ⊓ (n • u) = 0 := by
  induction n with
  | zero => simpa using inf_eq_right.mpr hv
  | succ k ih =>
    have hle : v ⊓ ((k + 1) • u) ≤ (v ⊓ k • u) + (v ⊓ u) := by
      rw [add_nsmul, one_nsmul]
      exact inf_add_le_inf_add_inf hv (nsmul_nonneg hu k) hu
    rw [ih, hvu, add_zero] at hle
    exact le_antisymm hle (le_inf hv (nsmul_nonneg hu (k + 1)))

private lemma im_apply_selfAdjoint_eq_zero {φ : WeakDual ℂ A}
    (hφ_pos : ∀ a : A, 0 ≤ a → 0 ≤ φ a) (x : selfAdjoint A) : (φ (x : A)).im = 0 := by
  have hdec : (x : A)⁺ - (x : A)⁻ = (x : A) :=
    CFC.posPart_sub_negPart (x : A) (selfAdjoint.isSelfAdjoint (x := x))
  have him_p : (φ (x : A)⁺).im = 0 :=
    (Complex.nonneg_iff.mp (hφ_pos _ (CFC.posPart_nonneg (x : A)))).2.symm
  have him_n : (φ (x : A)⁻).im = 0 :=
    (Complex.nonneg_iff.mp (hφ_pos _ (CFC.negPart_nonneg (x : A)))).2.symm
  rw [← hdec, map_sub, Complex.sub_im, him_p, him_n, sub_zero]

private lemma complex_eq_ofReal_re_selfAdjoint {φ : WeakDual ℂ A}
    (hφ_pos : ∀ a : A, 0 ≤ a → 0 ≤ φ a) (x : selfAdjoint A) :
    φ (x : A) = ((φ (x : A)).re : ℂ) :=
  Complex.ext rfl (im_apply_selfAdjoint_eq_zero hφ_pos x)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma realPart_I_smul_sa (a : A) :
    realPart (Complex.I • a) = -imaginaryPart a := by
  apply Subtype.ext
  simp

omit [PartialOrder A] [StarOrderedRing A] in
private lemma imaginaryPart_I_smul_sa (a : A) :
    imaginaryPart (Complex.I • a) = realPart a := by
  have h : Complex.I • a = (-(imaginaryPart a : A)) + Complex.I • (realPart a : A) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a, smul_add, smul_smul, Complex.I_mul_I]
    simp only [neg_one_smul]; abel
  have h_uniq := congrArg imaginaryPart h
  have him_neg : imaginaryPart (-(imaginaryPart a : A)) = 0 := by
    rw [map_neg, imaginaryPart_eq_zero_iff.mpr (selfAdjoint.isSelfAdjoint (x := imaginaryPart a)),
      neg_zero]
  have him_I : imaginaryPart (Complex.I • (realPart a : A)) = realPart a := by
    apply Subtype.ext
    rw [imaginaryPart_apply_coe, star_smul, Complex.star_def, Complex.conj_I,
      (selfAdjoint.isSelfAdjoint (x := realPart a)).star_eq]
    simp only [neg_smul, sub_neg_eq_add]
    rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [map_add, him_neg, zero_add, him_I] at h_uniq
  exact h_uniq

private lemma mem_stateSpace_and_pos_of_ne_zero
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0) :
    let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
    φ ∈ stateSpace A ∧ ∀ a : A, 0 ≤ a → 0 ≤ φ a := by
  intro φ
  have hφ_state : φ ∈ stateSpace A :=
    (mem_stateSpace_or_eq_zero_of_pullbackFunctional_extremePoints hφ₁).resolve_left hφ0
  exact ⟨hφ_state, fun a ha ↦ map_nonneg_of_mem_stateSpace hφ_state ha⟩

private lemma re_eq_zero_disjoint_of_pullbackFunctional_extremePoints
    [instLat : Lattice {a : A // 0 ≤ a}] (hlat : instLat.toPartialOrder = Subtype.partialOrder _)
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0)
    {u v : selfAdjoint A} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : (let _ := SelfAdjoint.instLatticeOfNonneg hlat; u ⊓ v = 0)) :
    (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (u : A)).re = 0 ∨
      (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (v : A)).re = 0 := by
  let _ := SelfAdjoint.instLatticeOfNonneg hlat
  let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  obtain ⟨_, hφ_pos⟩ := mem_stateSpace_and_pos_of_ne_zero hφ₁ hφ0
  let φ_re : selfAdjoint A → ℝ := fun x ↦ (φ (x : A)).re
  have hφ_re_add : ∀ x y : selfAdjoint A, φ_re (x + y) = φ_re x + φ_re y := fun x y ↦ by
    simp [φ_re, AddSubgroup.coe_add, map_add]
  have hφ_re_smul : ∀ (r : ℝ) (x : selfAdjoint A), φ_re (r • x) = r * φ_re x := fun r x ↦ by
    simp only [φ_re, selfAdjoint.val_smul, ← Complex.coe_smul]
    change ((toStrongDual φ) ((r : ℂ) • (x : A))).re = r * ((toStrongDual φ) (x : A)).re
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hφ_re_mono : Monotone φ_re := fun x y hxy ↦ by
    have hre : 0 ≤ (φ ((y : A) - (x : A))).re :=
      (Complex.nonneg_iff.mp (hφ_pos _ (sub_nonneg.mpr hxy))).1
    have hre' : 0 ≤ φ_re y - φ_re x := by
      simpa [φ_re, map_sub] using hre
    exact sub_nonneg.mp hre'
  let σ₀ : selfAdjoint A → ℝ := fun w ↦ sSup (Set.range fun n : ℕ ↦ φ_re (w ⊓ n • u))
  have hσ₀_bdd : ∀ {w : selfAdjoint A}, 0 ≤ w →
      BddAbove (Set.range fun n : ℕ ↦ φ_re (w ⊓ n • u)) := fun {_} _ ↦
    ⟨φ_re _, by rintro _ ⟨n, rfl⟩; exact hφ_re_mono inf_le_left⟩
  have hσ₀_nonneg : ∀ {w : selfAdjoint A}, 0 ≤ w → 0 ≤ σ₀ w := fun {w} hw ↦
    le_csSup (hσ₀_bdd hw) ⟨0, by simp [φ_re, inf_eq_right.mpr hw]⟩
  have hσ₀_le : ∀ {w : selfAdjoint A}, 0 ≤ w → σ₀ w ≤ φ_re w := fun {_} _ ↦
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hφ_re_mono inf_le_left)
  have hσ₀_add : ∀ {w₁ w₂ : selfAdjoint A}, 0 ≤ w₁ → 0 ≤ w₂ →
      σ₀ (w₁ + w₂) = σ₀ w₁ + σ₀ w₂ := fun {w₁ w₂} hw₁ hw₂ ↦ by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      have hle : (w₁ + w₂) ⊓ n • u ≤ (w₁ ⊓ n • u) + (w₂ ⊓ n • u) :=
        add_inf_le_inf_add_inf hw₁ hw₂ (nsmul_nonneg hu n)
      calc φ_re ((w₁ + w₂) ⊓ n • u)
          ≤ φ_re ((w₁ ⊓ n • u) + (w₂ ⊓ n • u)) := hφ_re_mono hle
        _ = φ_re (w₁ ⊓ n • u) + φ_re (w₂ ⊓ n • u) := hφ_re_add _ _
        _ ≤ σ₀ w₁ + σ₀ w₂ := add_le_add (le_csSup (hσ₀_bdd hw₁) ⟨n, rfl⟩)
            (le_csSup (hσ₀_bdd hw₂) ⟨n, rfl⟩)
    · have h1 : ∀ m : ℕ, φ_re (w₁ ⊓ m • u) + σ₀ w₂ ≤ σ₀ (w₁ + w₂) := fun m ↦ by
        rw [← le_sub_iff_add_le']
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        rw [le_sub_iff_add_le']
        have hle : (w₁ ⊓ m • u) + (w₂ ⊓ n • u) ≤ (w₁ + w₂) ⊓ (m + n) • u := by
          refine le_inf (add_le_add inf_le_left inf_le_left) ?_
          rw [add_nsmul]
          exact add_le_add inf_le_right inf_le_right
        calc φ_re (w₁ ⊓ m • u) + φ_re (w₂ ⊓ n • u)
            = φ_re ((w₁ ⊓ m • u) + (w₂ ⊓ n • u)) := (hφ_re_add _ _).symm
          _ ≤ φ_re ((w₁ + w₂) ⊓ (m + n) • u) := hφ_re_mono hle
          _ ≤ σ₀ (w₁ + w₂) := le_csSup (hσ₀_bdd (add_nonneg hw₁ hw₂)) ⟨m + n, rfl⟩
      rw [← le_sub_iff_add_le]
      exact csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨m, rfl⟩; rw [le_sub_iff_add_le]; exact h1 m)
  have hσ₀_smul : ∀ {r : ℝ} {w : selfAdjoint A}, 0 ≤ r → 0 ≤ w →
      σ₀ (r • w) = r * σ₀ w := fun {r w} hr hw ↦ by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp only [zero_smul, zero_mul]
      have h0 : (fun n : ℕ ↦ φ_re (0 ⊓ n • u)) = fun _ ↦ 0 := funext fun n ↦ by
        simp [φ_re, inf_eq_left.mpr (nsmul_nonneg hu n)]
      simp [σ₀, h0]
    · have hr_smul_inf : ∀ a b : selfAdjoint A, r • (a ⊓ b) = (r • a) ⊓ (r • b) := fun a b ↦
        (OrderIso.smulRight (α := ℝ) (β := selfAdjoint A) hrpos).map_inf a b
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        obtain ⟨M, hM⟩ := exists_nat_ge ((n : ℝ) / r)
        have hnu : (n • u) ≤ r • (M • u) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          exact smul_le_smul_of_nonneg_right ((div_le_iff₀' hrpos).mp hM) hu
        have hle : (r • w) ⊓ n • u ≤ r • (w ⊓ M • u) := by
          rw [hr_smul_inf]; exact inf_le_inf_left _ hnu
        calc φ_re ((r • w) ⊓ n • u) ≤ φ_re (r • (w ⊓ M • u)) := hφ_re_mono hle
          _ = r * φ_re (w ⊓ M • u) := hφ_re_smul r _
          _ ≤ r * σ₀ w := mul_le_mul_of_nonneg_left (le_csSup (hσ₀_bdd hw) ⟨M, rfl⟩) hrpos.le
      · rw [← le_div_iff₀' hrpos]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        rw [le_div_iff₀' hrpos]
        obtain ⟨N, hN⟩ := exists_nat_ge (r * (k : ℝ))
        have hkN : r • (k • u) ≤ N • u := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          exact smul_le_smul_of_nonneg_right hN hu
        have hle : r • (w ⊓ k • u) ≤ (r • w) ⊓ N • u := by
          rw [hr_smul_inf]; exact inf_le_inf_left _ hkN
        calc r * φ_re (w ⊓ k • u) = φ_re (r • (w ⊓ k • u)) := (hφ_re_smul r _).symm
          _ ≤ φ_re ((r • w) ⊓ N • u) := hφ_re_mono hle
          _ ≤ σ₀ (r • w) := le_csSup (hσ₀_bdd (smul_nonneg hrpos.le hw)) ⟨N, rfl⟩
  let σ_sa : selfAdjoint A → ℝ := fun x ↦ σ₀ (x ⊔ 0) - σ₀ ((-x) ⊔ 0)
  have hσ_sa_sub : ∀ {x w₁ w₂ : selfAdjoint A}, 0 ≤ w₁ → 0 ≤ w₂ → x = w₁ - w₂ →
      σ_sa x = σ₀ w₁ - σ₀ w₂ := fun {x w₁ w₂} hw₁ hw₂ hx ↦ by
    have hsum : (x ⊔ 0) + w₂ = ((-x) ⊔ 0) + w₁ := by
      have hsub : (x ⊔ 0) - ((-x) ⊔ 0) = w₁ - w₂ := (posPart_sub_negPart x).trans hx
      calc (x ⊔ 0) + w₂ = ((x ⊔ 0) - ((-x) ⊔ 0)) + ((-x) ⊔ 0) + w₂ := by abel
        _ = (w₁ - w₂) + ((-x) ⊔ 0) + w₂ := by rw [hsub]
        _ = ((-x) ⊔ 0) + w₁ := by abel
    have heq := congrArg σ₀ hsum
    rw [hσ₀_add le_sup_right hw₂, hσ₀_add le_sup_right hw₁] at heq
    linarith
  have hσ_sa_nonneg : ∀ {x : selfAdjoint A}, 0 ≤ x → σ_sa x = σ₀ x := fun {x} hx ↦ by
    have h := hσ_sa_sub hx le_rfl (sub_zero x).symm
    have hz : σ₀ 0 = 0 := by
      have h0 : (fun n : ℕ ↦ φ_re (0 ⊓ n • u)) = fun _ ↦ 0 := funext fun n ↦ by
        simp [φ_re, inf_eq_left.mpr (nsmul_nonneg hu n)]
      simp [σ₀, h0]
    linarith
  have hσ_sa_add : ∀ x y : selfAdjoint A, σ_sa (x + y) = σ_sa x + σ_sa y := fun x y ↦ by
    have hx : x = (x ⊔ 0) - ((-x) ⊔ 0) := by
      simpa [posPart_def, negPart_def] using (posPart_sub_negPart x).symm
    have hy : y = (y ⊔ 0) - ((-y) ⊔ 0) := by
      simpa [posPart_def, negPart_def] using (posPart_sub_negPart y).symm
    have hxy : x + y = ((x ⊔ 0) + (y ⊔ 0)) - (((-x) ⊔ 0) + ((-y) ⊔ 0)) := by
      conv_lhs => rw [hx, hy]
      abel
    rw [hσ_sa_sub (add_nonneg le_sup_right le_sup_right) (add_nonneg le_sup_right le_sup_right) hxy,
      hσ₀_add le_sup_right le_sup_right, hσ₀_add le_sup_right le_sup_right]
    dsimp only [σ_sa]; ring
  have hσ_sa_smul : ∀ (r : ℝ) (x : selfAdjoint A), σ_sa (r • x) = r * σ_sa x := fun r x ↦ by
    have hx : x = (x ⊔ 0) - ((-x) ⊔ 0) := by
      simpa [posPart_def, negPart_def] using (posPart_sub_negPart x).symm
    rcases le_total 0 r with hr | hr
    · have hrx : r • x = (r • (x ⊔ 0)) - (r • ((-x) ⊔ 0)) := by
        conv_lhs => rw [hx]
        rw [smul_sub]
      rw [hσ_sa_sub (smul_nonneg hr le_sup_right) (smul_nonneg hr le_sup_right) hrx,
        hσ₀_smul hr le_sup_right, hσ₀_smul hr le_sup_right]
      dsimp only [σ_sa]; ring
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hrx : r • x = ((-r) • ((-x) ⊔ 0)) - ((-r) • (x ⊔ 0)) := by
        conv_lhs => rw [hx]
        rw [smul_sub]
        simp only [neg_smul, sub_neg_eq_add, neg_add_eq_sub]
      rw [hσ_sa_sub (smul_nonneg hnr le_sup_right) (smul_nonneg hnr le_sup_right) hrx,
        hσ₀_smul hnr le_sup_right, hσ₀_smul hnr le_sup_right]
      dsimp only [σ_sa]; ring
  let ψ : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun a := (σ_sa (realPart a) : ℂ) + Complex.I * (σ_sa (imaginaryPart a) : ℂ)
        map_add' a b := by simp only [map_add, hσ_sa_add, Complex.ofReal_add]; ring
        map_smul' c a := by
          have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
          have hca : c • a = c.re • a + c.im • (Complex.I • a) := by
            calc c • a = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • a := by rw [← hc]
              _ = (c.re : ℂ) • a + (c.im : ℂ) • (Complex.I • a) := by rw [add_smul, mul_smul]
              _ = c.re • a + c.im • (Complex.I • a) := rfl
          have hreal_r : realPart (c.re • a) = c.re • realPart a := map_smul realPart c.re a
          have himag_r : imaginaryPart (c.re • a) = c.re • imaginaryPart a :=
            map_smul imaginaryPart c.re a
          have hreal_i : realPart (c.im • (Complex.I • a)) = c.im • (-imaginaryPart a) := by
            rw [map_smul, realPart_I_smul_sa]
          have himag_i : imaginaryPart (c.im • (Complex.I • a)) = c.im • realPart a := by
            rw [map_smul, imaginaryPart_I_smul_sa]
          have hneg : σ_sa (-imaginaryPart a) = -σ_sa (imaginaryPart a) := by
            simpa using hσ_sa_smul (-1) (imaginaryPart a)
          rw [hca, map_add, map_add, hreal_r, himag_r, hreal_i, himag_i, hσ_sa_add, hσ_sa_add,
            hσ_sa_smul, hσ_sa_smul, hσ_sa_smul, hσ_sa_smul, hneg]
          simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_neg]
          conv_rhs => rw [hc]
          linear_combination -((σ_sa (imaginaryPart a) : ℂ) * (c.im : ℂ)) * Complex.I_sq }
      fun a ha ↦ by
        have him : imaginaryPart a = 0 := imaginaryPart_eq_zero_iff.mpr ha.isSelfAdjoint
        have hre_eq : (realPart a : A) = a := by
          simpa [him] using realPart_add_I_smul_imaginaryPart a
        have hre_nn : (0 : selfAdjoint A) ≤ realPart a := by
          change (0 : A) ≤ (realPart a : A); rwa [hre_eq]
        change 0 ≤ (σ_sa (realPart a) : ℂ) + Complex.I * (σ_sa (imaginaryPart a) : ℂ)
        have h0_im : σ_sa 0 = 0 := by simpa using hσ_sa_smul 0 0
        rw [him, h0_im, Complex.ofReal_zero, mul_zero, add_zero, hσ_sa_nonneg hre_nn]
        exact_mod_cast (hσ₀_nonneg hre_nn)
  have hψ_le : ∀ a : A, 0 ≤ a → ψ a ≤ φ a := fun a ha ↦ by
    have him : imaginaryPart a = 0 := imaginaryPart_eq_zero_iff.mpr ha.isSelfAdjoint
    have hre_eq : (realPart a : A) = a := by simpa [him] using realPart_add_I_smul_imaginaryPart a
    have hre_nn : (0 : selfAdjoint A) ≤ realPart a := by
      change (0 : A) ≤ (realPart a : A); rwa [hre_eq]
    have h0_im : σ_sa 0 = 0 := by simpa using hσ_sa_smul 0 0
    have hψ_val : ψ a = (σ₀ (realPart a) : ℂ) := by
      change (σ_sa (realPart a) : ℂ) + Complex.I * (σ_sa (imaginaryPart a) : ℂ) = _
      rw [him, h0_im, Complex.ofReal_zero, mul_zero, add_zero, hσ_sa_nonneg hre_nn]
    have hφ_val : φ a = (φ_re (realPart a) : ℂ) := by
      dsimp [φ_re]; conv_lhs => rw [← hre_eq]
      exact complex_eq_ofReal_re_selfAdjoint hφ_pos (realPart a)
    rw [hψ_val, hφ_val]
    exact_mod_cast (hσ₀_le hre_nn)
  obtain ⟨r, -, _, hr_eq⟩ :=
    exists_smul_eq_of_le_pullbackFunctional_extremePoints hφ₁ hφ0 hψ_le
  have hψ_sa : ∀ w : selfAdjoint A, 0 ≤ w → (ψ (w : A)).re = σ₀ w := fun w hw ↦ by
    have him : imaginaryPart (w : A) = 0 :=
      imaginaryPart_eq_zero_iff.mpr (selfAdjoint.isSelfAdjoint)
    have hre_w : realPart (w : A) = w := Subtype.ext (by
      rw [← realPart_add_I_smul_imaginaryPart (w : A), him]; simp)
    have h0_im : σ_sa 0 = 0 := by simpa using hσ_sa_smul 0 0
    change ((σ_sa (realPart (w : A)) : ℂ) + Complex.I * (σ_sa (imaginaryPart (w : A)) : ℂ)).re = _
    rw [him, h0_im, hre_w, hσ_sa_nonneg hw]; simp
  have hσ₀_u : σ₀ u = φ_re u := le_antisymm (hσ₀_le hu) (by
    simpa [inf_eq_left.mpr (by rw [one_nsmul] : u ≤ 1 • u)] using le_csSup (hσ₀_bdd hu) ⟨1, rfl⟩)
  have hσ₀_v : σ₀ v = 0 := by
    have h0 : (fun n : ℕ ↦ φ_re (v ⊓ n • u)) = fun _ ↦ 0 := funext fun n ↦ by
      rw [inf_nsmul_eq_zero hv hu (inf_comm u v ▸ huv) n]; simp [φ_re]
    simp [σ₀, h0]
  have hru : r * φ_re u = φ_re u := by
    have h := congrArg Complex.re (hr_eq (u : A))
    rw [hψ_sa u hu, hσ₀_u, Complex.re_ofReal_mul] at h; exact h.symm
  have hrv : r * φ_re v = 0 := by
    have h := congrArg Complex.re (hr_eq (v : A))
    rw [hψ_sa v hv, hσ₀_v, Complex.re_ofReal_mul] at h; exact h.symm
  rcases mul_eq_zero.mp (by linarith : (1 - r) * φ_re u = 0) with hr1 | hu0
  · right; rw [show r = 1 by linarith, one_mul] at hrv; exact hrv
  · left; exact hu0

/-- On `selfAdjoint A`, every nonzero pure-state restriction preserves binary suprema in the
real part: `(φ (x ⊔ y : A)).re = max (φ x).re (φ y).re`. -/
theorem map_sup_re_of_pullbackFunctional_extremePoints
    [instLat : Lattice {a : A // 0 ≤ a}] (hlat : instLat.toPartialOrder = Subtype.partialOrder _)
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0)
    (x y : selfAdjoint A) :
    (let _ := SelfAdjoint.instLatticeOfNonneg hlat;
      (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
        ((x ⊔ y : selfAdjoint A) : A)).re) =
      max (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (x : A)).re
        (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (y : A)).re := by
  let _ := SelfAdjoint.instLatticeOfNonneg hlat
  dsimp only
  let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  let z := x - y
  have hdisj := re_eq_zero_disjoint_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0
    (posPart_nonneg z) (negPart_nonneg z) (posPart_inf_negPart_eq_zero z)
  have hsup : ((x ⊔ y : selfAdjoint A) : A) = ((z ⊔ 0 : selfAdjoint A) : A) + (y : A) := by
    have hz : x ⊔ y = (z ⊔ 0) + y := by dsimp [z]; rw [sup_add, sub_add_cancel, zero_add]
    rw [hz, AddSubgroup.coe_add]
  have hdec : (z : A) = ((z ⊔ 0 : selfAdjoint A) : A) - (((-z) ⊔ 0 : selfAdjoint A) : A) := by
    simpa [posPart_def, negPart_def] using congrArg Subtype.val (posPart_sub_negPart z).symm
  have hlin : (φ (x : A)).re - (φ (y : A)).re =
      (φ ((z ⊔ 0 : selfAdjoint A) : A)).re - (φ (((-z) ⊔ 0 : selfAdjoint A) : A)).re := by
    have h1 := congrArg (fun a ↦ (φ a).re) hdec
    rw [show (z : A) = (x : A) - (y : A) from rfl, map_sub, map_sub,
      Complex.sub_re, Complex.sub_re] at h1
    exact h1
  rw [hsup, map_add, Complex.add_re]
  rcases hdisj with hp0 | hn0
  · have hxy : (φ (x : A)).re ≤ (φ (y : A)).re := by
      have hp0' : (φ ((z ⊔ 0 : selfAdjoint A) : A)).re = 0 := hp0
      have hnn : 0 ≤ (φ (((-z) ⊔ 0 : selfAdjoint A) : A)).re :=
        (Complex.nonneg_iff.mp ((mem_stateSpace_and_pos_of_ne_zero hφ₁ hφ0).2 _
          (le_sup_right : (0 : selfAdjoint A) ≤ (-z) ⊔ 0))).1
      linarith
    rw [show (φ ((z ⊔ 0 : selfAdjoint A) : A)).re = 0 from hp0, zero_add, max_eq_right hxy]
  · have hn0' : (φ (((-z) ⊔ 0 : selfAdjoint A) : A)).re = 0 := hn0
    have hyx : (φ (y : A)).re ≤ (φ (x : A)).re := by
      have hp_nn : 0 ≤ (φ ((z ⊔ 0 : selfAdjoint A) : A)).re :=
        (Complex.nonneg_iff.mp ((mem_stateSpace_and_pos_of_ne_zero hφ₁ hφ0).2 _
          (le_sup_right : (0 : selfAdjoint A) ≤ z ⊔ 0))).1
      linarith
    rw [max_eq_left hyx]
    linarith

/-- On `selfAdjoint A`, every nonzero pure-state restriction preserves the lattice absolute value:
`φ (|b| : A) = (|(φ (b : A)).re| : ℂ)`. -/
theorem map_abs_of_pullbackFunctional_extremePoints
    [instLat : Lattice {a : A // 0 ≤ a}] (hlat : instLat.toPartialOrder = Subtype.partialOrder _)
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0)
    (b : selfAdjoint A) :
    (let _ := SelfAdjoint.instLatticeOfNonneg hlat;
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
        ((|b| : selfAdjoint A) : A)) =
      ((|(pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (b : A)).re| : ℝ) :
        ℂ) := by
  let _ := SelfAdjoint.instLatticeOfNonneg hlat
  dsimp only
  obtain ⟨_, hφ_pos⟩ := mem_stateSpace_and_pos_of_ne_zero hφ₁ hφ0
  have hsup := map_sup_re_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0 b (-b)
  have h_abs : |b| = b ⊔ (-b) := rfl
  have h_neg : (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
      ((-b : selfAdjoint A) : A)).re =
      -(pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (b : A)).re := by
    simp
  have hre : (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
      ((|b| : selfAdjoint A) : A)).re =
      |(pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (b : A)).re| := by
    rw [h_abs, hsup, h_neg, abs_eq_max_neg]
  rw [complex_eq_ofReal_re_selfAdjoint hφ_pos |b|, hre]

private lemma gns_inr_apply_eq_zero_of_nonneg (φ₁ : WeakDual ℂ A⁺¹) (hφ₁ : φ₁ ∈ stateSpace A⁺¹)
    {a : A} (ha : 0 ≤ a) (h0 : φ₁ (a : A⁺¹) = 0) :
    let φ₁_pos := stateToPositiveLinearMap φ₁ hφ₁
    φ₁_pos.gnsStarAlgHom (a : A⁺¹) φ₁_pos.gnsVector = 0 := by
  let φ₁_pos := stateToPositiveLinearMap φ₁ hφ₁
  let π₁ := φ₁_pos.gnsStarAlgHom
  let Ω := φ₁_pos.gnsVector
  obtain ⟨w, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Unitization.inr_nonneg_iff.mpr ha)
  have h_inner : ⟪π₁ w Ω, π₁ w Ω⟫_ℂ = 0 := by
    calc ⟪π₁ w Ω, π₁ w Ω⟫_ℂ = ⟪Ω, (π₁ w).adjoint (π₁ w Ω)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right (π₁ w) Ω (π₁ w Ω)).symm
      _ = ⟪Ω, π₁ (star w * w) Ω⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, map_mul]
          rfl
      _ = φ₁ (a : A⁺¹) := by
          rw [← hw]
          simp [π₁, Ω, φ₁_pos]
      _ = 0 := h0
  have hw0 : π₁ w Ω = 0 := inner_self_eq_zero.mp h_inner
  calc π₁ (a : A⁺¹) Ω = π₁ (star w * w) Ω := by rw [hw]
    _ = π₁ (star w) (π₁ w Ω) := by rw [map_mul]; rfl
    _ = 0 := by rw [hw0, map_zero]

private lemma abs_add_self_nonneg_sa {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (b : G) : 0 ≤ |b| + b := by
  have hneg : -b ≤ |b| := neg_le_abs b
  simpa [add_comm] using add_le_add_right hneg b

private lemma abs_sub_self_nonneg_sa {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (b : G) : 0 ≤ |b| - b :=
  sub_nonneg.mpr (le_abs_self b)

private lemma gns_apply_eq_zero_of_abs_and_apply_zero
    [instLat : Lattice {a : A // 0 ≤ a}] (hlat : instLat.toPartialOrder = Subtype.partialOrder _)
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0)
    (b : selfAdjoint A)
    (hφ_b : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (b : A) = 0) :
    let φ₁_pos := stateToPositiveLinearMap φ₁ hφ₁.1
    φ₁_pos.gnsStarAlgHom ((b : A) : A⁺¹) φ₁_pos.gnsVector = 0 := by
  let _ := SelfAdjoint.instLatticeOfNonneg hlat
  let φ₁_pos := stateToPositiveLinearMap φ₁ hφ₁.1
  let π₁ := φ₁_pos.gnsStarAlgHom
  let Ω := φ₁_pos.gnsVector
  have hφ_c : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
      ((|b| : selfAdjoint A) : A) = 0 := by
    simpa [hφ_b] using map_abs_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0 b
  have hadd_nn_sa : (0 : selfAdjoint A) ≤ |b| + b := abs_add_self_nonneg_sa b
  have hadd_nn : (0 : A) ≤ ((|b| + b : selfAdjoint A) : A) := hadd_nn_sa
  have hsub_nn_sa : (0 : selfAdjoint A) ≤ |b| - b := abs_sub_self_nonneg_sa b
  have hsub_nn : (0 : A) ≤ ((|b| - b : selfAdjoint A) : A) := hsub_nn_sa
  have h_pi_add : π₁ (((|b| + b : selfAdjoint A) : A) : A⁺¹) Ω = 0 :=
    gns_inr_apply_eq_zero_of_nonneg φ₁ hφ₁.1 hadd_nn (by
      rw [← Unitization.inrNonUnitalStarAlgHom_apply (R := ℂ),
        ← pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ _,
        AddSubgroup.coe_add, map_add, hφ_c, hφ_b, add_zero])
  have h_pi_sub : π₁ (((|b| - b : selfAdjoint A) : A) : A⁺¹) Ω = 0 :=
    gns_inr_apply_eq_zero_of_nonneg φ₁ hφ₁.1 hsub_nn (by
      rw [← Unitization.inrNonUnitalStarAlgHom_apply (R := ℂ),
        ← pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ _,
        AddSubgroup.coe_sub, map_sub, hφ_c, hφ_b, sub_zero])
  have h2 : (2 : ℂ) • π₁ ((b : A) : A⁺¹) Ω = 0 := by
    have hadd_eq : π₁ (((|b| + b : selfAdjoint A) : A) : A⁺¹) Ω =
        π₁ (((|b| : selfAdjoint A) : A) : A⁺¹) Ω + π₁ ((b : A) : A⁺¹) Ω := by
      rw [AddSubgroup.coe_add, Unitization.inr_add, map_add, add_apply]
    have hsub_eq : π₁ (((|b| - b : selfAdjoint A) : A) : A⁺¹) Ω =
        π₁ (((|b| : selfAdjoint A) : A) : A⁺¹) Ω - π₁ ((b : A) : A⁺¹) Ω := by
      rw [AddSubgroup.coe_sub, Unitization.inr_sub, map_sub, sub_apply]
    rw [hadd_eq] at h_pi_add
    rw [hsub_eq] at h_pi_sub
    calc (2 : ℂ) • π₁ ((b : A) : A⁺¹) Ω
        = (π₁ (((|b| : selfAdjoint A) : A) : A⁺¹) Ω + π₁ ((b : A) : A⁺¹) Ω) -
            (π₁ (((|b| : selfAdjoint A) : A) : A⁺¹) Ω - π₁ ((b : A) : A⁺¹) Ω) := by
          rw [two_smul]; abel
      _ = 0 - 0 := by rw [h_pi_add, h_pi_sub]
      _ = 0 := sub_zero 0
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Multiplicativity of pure-state restrictions (Sherman 1951).** If `{a : A // 0 ≤ a}` is a
compatible lattice, then every nonzero restriction `φ` of `φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹)`
to `A` is multiplicative: `φ (x * y) = φ x * φ y` for all `x, y : A`. -/
theorem map_mul_of_pullbackFunctional_extremePoints
    [instLat : Lattice {a : A // 0 ≤ a}] (hlat : instLat.toPartialOrder = Subtype.partialOrder _)
    {φ₁ : WeakDual ℂ A⁺¹} (hφ₁ : φ₁ ∈ extremePoints ℝ (stateSpace A⁺¹))
    (hφ0 : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ≠ 0) (x y : A) :
    pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (x * y) =
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ x *
        pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ y := by
  let φ := pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
  obtain ⟨hφ_state, hφ_pos⟩ := mem_stateSpace_and_pos_of_ne_zero hφ₁ hφ0
  let φ₁_pos : A⁺¹ →ₚ[ℂ] ℂ := stateToPositiveLinearMap φ₁ hφ₁.1
  let π₁ := φ₁_pos.gnsStarAlgHom
  let Ω : φ₁_pos.GNS := φ₁_pos.gnsVector
  have h_inner_eq : ∀ z : A⁺¹, ⟪Ω, π₁ z Ω⟫_ℂ = φ₁ z := fun z ↦ by simp [π₁, Ω, φ₁_pos]
  have h_sa_mul : ∀ d a : selfAdjoint A, φ ((d : A) * (a : A)) = φ (d : A) * φ (a : A) := by
    intro d a
    have hl := CStarAlgebra.increasingApproximateUnit A
    have hφ_lim : Tendsto (fun e : A ↦ (φ e).re) (CStarAlgebra.approximateUnit A) (𝓝 1) := by
      have h1 := tendsto_approximateUnit_norm_of_map_nonneg hφ_pos
      rw [norm_toStrongDual_of_mem_stateSpace hφ_state, Complex.ofReal_one] at h1
      exact (Complex.continuous_re.tendsto (1 : ℂ)).comp h1
    have h_ev_pos : ∀ᶠ e : A in CStarAlgebra.approximateUnit A, 0 < (φ e).re :=
      hφ_lim.eventually (lt_mem_nhds zero_lt_one)
    have h_ev_eq : ∀ᶠ e : A in CStarAlgebra.approximateUnit A,
        φ ((d : A) * (a : A)) =
          (((φ (a : A)).re / (φ e).re : ℝ) : ℂ) * φ ((d : A) * e) := by
      filter_upwards [hl.eventually_nonneg, h_ev_pos] with e he0 hepos
      let e_sa : selfAdjoint A := ⟨e, he0.isSelfAdjoint⟩
      let t : ℝ := (φ (a : A)).re / (φ e).re
      let b : selfAdjoint A := a - t • e_sa
      have hφ_b : φ (b : A) = 0 := by
        have ha_c : φ (a : A) = ((φ (a : A)).re : ℂ) :=
          complex_eq_ofReal_re_selfAdjoint hφ_pos a
        have he_c : φ (e_sa : A) = ((φ e).re : ℂ) :=
          complex_eq_ofReal_re_selfAdjoint hφ_pos e_sa
        change φ ((a : A) - t • e) = 0
        have hsm : φ (t • e) = (t : ℂ) * φ e := by
          change (toStrongDual φ) ((t : ℂ) • e) = _; rw [map_smul, smul_eq_mul, toStrongDual_apply]
        rw [map_sub, hsm, ha_c, he_c]; dsimp [t]; push_cast
        rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hepos.ne'), sub_self]
      have h_pi_b : π₁ ((b : A) : A⁺¹) Ω = 0 :=
        gns_apply_eq_zero_of_abs_and_apply_zero hlat hφ₁ hφ0 b hφ_b
      have h_zero_prod : φ ((d : A) * (b : A)) = 0 := by
        have h1 : ⟪π₁ ((d : A) : A⁺¹) Ω, π₁ ((b : A) : A⁺¹) Ω⟫_ℂ = 0 := by
          rw [h_pi_b, inner_zero_right]
        have hadj : (π₁ ((d : A) : A⁺¹)).adjoint = π₁ ((d : A) : A⁺¹) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← Unitization.inr_star,
            (selfAdjoint.isSelfAdjoint (x := d)).star_eq]
        rw [← ContinuousLinearMap.adjoint_inner_right, hadj] at h1
        change ⟪Ω, (π₁ ((d : A) : A⁺¹) * π₁ ((b : A) : A⁺¹)) Ω⟫_ℂ = 0 at h1
        rw [← map_mul, ← Unitization.inr_mul, h_inner_eq] at h1
        exact (TauCeti.pullbackFunctional_apply (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
          ((d : A) * (b : A))).trans h1
      have hmul_b : (d : A) * (b : A) = (d : A) * (a : A) - t • ((d : A) * e) := by
        change (d : A) * ((a : A) - t • e) = _
        rw [mul_sub, ← Complex.coe_smul, mul_smul_comm, Complex.coe_smul]
      rw [hmul_b, map_sub] at h_zero_prod
      have hsm : φ (t • ((d : A) * e)) = (t : ℂ) * φ ((d : A) * e) := by
        change (toStrongDual φ) ((t : ℂ) • ((d : A) * e)) = _
        rw [map_smul, smul_eq_mul, toStrongDual_apply]
      rw [hsm, sub_eq_zero] at h_zero_prod
      exact h_zero_prod
    have hlim_rhs : Tendsto (fun e : A ↦ (((φ (a : A)).re / (φ e).re : ℝ) : ℂ) * φ ((d : A) * e))
        (CStarAlgebra.approximateUnit A) (𝓝 (φ (d : A) * φ (a : A))) := by
      have h1 : Tendsto (fun e : A ↦ (((φ (a : A)).re / (φ e).re : ℝ) : ℂ))
          (CStarAlgebra.approximateUnit A) (𝓝 ((φ (a : A)).re : ℂ)) := by
        have hdiv : Tendsto (fun e : A ↦ (φ (a : A)).re / (φ e).re)
            (CStarAlgebra.approximateUnit A) (𝓝 ((φ (a : A)).re / 1)) :=
          tendsto_const_nhds.div hφ_lim one_ne_zero
        rw [div_one] at hdiv
        exact (Complex.continuous_ofReal.tendsto _).comp hdiv
      have h2 : Tendsto (fun e : A ↦ φ ((d : A) * e)) (CStarAlgebra.approximateUnit A)
          (𝓝 (φ (d : A))) :=
        (toStrongDual φ).continuous.continuousAt.tendsto.comp (hl.tendsto_mul_left (d : A))
      have hmul := h1.mul h2
      rw [← complex_eq_ofReal_re_selfAdjoint hφ_pos a, mul_comm (φ (a : A)) (φ (d : A))] at hmul
      exact hmul
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' h_ev_eq) hlim_rhs
  have hx_dec : x = (realPart x : A) + Complex.I • (imaginaryPart x : A) :=
    (realPart_add_I_smul_imaginaryPart x).symm
  have hy_dec : y = (realPart y : A) + Complex.I • (imaginaryPart y : A) :=
    (realPart_add_I_smul_imaginaryPart y).symm
  conv_lhs => rw [hx_dec, hy_dec]
  conv_rhs => rw [hx_dec, hy_dec]
  have hlin_add : ∀ u v : A,
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (u + v) =
        pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ u +
          pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ v := fun u v ↦
    map_add (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁) u v
  have hlin_smul : ∀ (c : ℂ) (u : A),
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ (c • u) =
        c * pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ u := fun c u ↦
    (toStrongDual (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁)).map_smul c u
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hlin_add, hlin_smul]
  dsimp only [φ] at h_sa_mul
  simp only [h_sa_mul]
  ring

end LatticeHomomorphismAndGNS

end TauCeti

/-! ### Section 3: Sherman's Theorem, Gelfand–Naimark, and Self-Adjoint Representation -/

namespace CStarAlgebra

section Sherman
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Sherman's theorem (1951).** If the positive cone `{a : A // 0 ≤ a}` of a complex
$C^*$-algebra `A` is a lattice with respect to the $C^*$-order, then `A` is commutative. -/
theorem mul_comm_of_lattice_nonneg [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) (x y : A) : x * y = y * x := by
  have hz_eq : ((x * y - y * x : A) : A⁺¹) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    obtain ⟨φ₁, hφ₁, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self
      ((x * y - y * x : A) : A⁺¹)
    have hval' : φ₁ (star ((x * y - y * x : A) : A⁺¹) * ((x * y - y * x : A) : A⁺¹)) = 0 := by
      let φ := TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁
      have hcomm : φ (x * y - y * x) = 0 := by
        by_cases hφ0 : φ = 0
        · rw [hφ0]; rfl
        · rw [map_sub, TauCeti.map_mul_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0 x y,
            TauCeti.map_mul_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0 y x,
            mul_comm (φ x) (φ y), sub_self]
      have h_inr : φ (star (x * y - y * x) * (x * y - y * x)) = 0 := by
        by_cases hφ0 : φ = 0
        · rw [hφ0]; rfl
        · rw [TauCeti.map_mul_of_pullbackFunctional_extremePoints hlat hφ₁ hφ0 _ _, hcomm, mul_zero]
      simpa [φ, Unitization.inr_mul, Unitization.inr_star] using h_inr
    have hnorm : (‖((x * y - y * x : A) : A⁺¹)‖ ^ 2 : ℂ) = 0 := hval.symm.trans hval'
    exact Complex.ofReal_eq_zero.mp (by simpa using hnorm)
  exact sub_eq_zero.mp (Unitization.inr_injective (R := ℂ) (by simpa using hz_eq))

/-- Commutative non-unital $C^*$-algebra structure induced by a compatible lattice on
`{a : A // 0 ≤ a}`. -/
@[instance_reducible]
noncomputable def nonUnitalCommCStarAlgebraOfLatticeNonneg
    [instLat : Lattice {a : A // 0 ≤ a}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) : NonUnitalCommCStarAlgebra A where
  mul_comm := mul_comm_of_lattice_nonneg hlat

/-- Commutative unital $C^*$-algebra structure induced by a compatible lattice on `{a : A // 0 ≤ a}`
when `A` is unital. -/
@[instance_reducible]
noncomputable def commCStarAlgebraOfLatticeNonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [instLat : Lattice {b : B // 0 ≤ b}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) : CommCStarAlgebra B where
  mul_comm := mul_comm_of_lattice_nonneg hlat

end Sherman

section GelfandNaimark

/-- The augmentation character `z ↦ z.fst` in `characterSpace ℂ B⁺¹`. -/
noncomputable def unitizationFstCharacter (B : Type*) [NonUnitalCStarAlgebra B] :
    characterSpace ℂ B⁺¹ :=
  let φ : WeakDual ℂ B⁺¹ :=
    { toFun z := z.fst
      map_add' _ _ := Unitization.fst_add _ _
      map_smul' _ _ := rfl
      cont := Unitization.continuous_fst }
  ⟨φ, ⟨fun h ↦ one_ne_zero (α := ℂ) (by
      have h1 := DFunLike.congr_fun h (1 : B⁺¹)
      change (1 : B⁺¹).fst = (0 : ℂ) at h1
      simp at h1),
    fun x y ↦ Unitization.fst_mul x y⟩⟩

/-- Definitional unfolding of `CStarAlgebra.unitizationFstCharacter`. -/
theorem unitizationFstCharacter_def (B : Type*) [NonUnitalCStarAlgebra B] :
    (unitizationFstCharacter B : B⁺¹ → ℂ) = fun z ↦ z.fst :=
  rfl

/-- Evaluation formula for `CStarAlgebra.unitizationFstCharacter`. -/
@[simp, grind =]
theorem unitizationFstCharacter_apply (B : Type*) [NonUnitalCStarAlgebra B] (z : B⁺¹) :
    unitizationFstCharacter B z = z.fst :=
  rfl

/-- **Unital commutative Gelfand–Naimark theorem.** Every unital commutative complex $C^*$-algebra
`B` is isometrically $\ast$-isomorphic to `C(K, ℂ)` for a compact Hausdorff space `K`. -/
theorem exists_compactSpace_starAlgEquiv_isometry (B : Type u) [CommCStarAlgebra B] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (Φ : B ≃⋆ₐ[ℂ] C(K, ℂ)), Isometry Φ :=
  ⟨↥(characterSpace ℂ B), inferInstance, inferInstance, inferInstance, gelfandStarTransform B,
    StarAlgEquiv.isometry (gelfandStarTransform B)⟩

private lemma range_nonUnitalGelfand_eq (B : Type*) [NonUnitalCommCStarAlgebra B] :
    Set.range ((gelfandStarTransform B⁺¹).toNonUnitalStarAlgHom.comp
        (Unitization.inrNonUnitalStarAlgHom ℂ B)) =
      {f : C(characterSpace ℂ B⁺¹, ℂ) | f (unitizationFstCharacter B) = 0} := by
  ext f
  simp only [Set.mem_range, NonUnitalStarAlgHom.coe_comp, Function.comp_apply,
    Unitization.inrNonUnitalStarAlgHom_apply, Set.mem_ofPred_eq]
  refine ⟨?_, fun hf0 ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    change (gelfandTransform ℂ B⁺¹ (b : B⁺¹)) (unitizationFstCharacter B) = 0
    rw [gelfandTransform_apply_apply]
    simp
  · obtain ⟨z, hz⟩ := (gelfandStarTransform B⁺¹).surjective f
    have hfst : z.fst = 0 := by
      have hk := congrArg (fun g : C(characterSpace ℂ B⁺¹, ℂ) ↦ g (unitizationFstCharacter B)) hz
      change (gelfandTransform ℂ B⁺¹ z) (unitizationFstCharacter B) =
          f (unitizationFstCharacter B) at hk
      rw [gelfandTransform_apply_apply, unitizationFstCharacter_apply] at hk
      exact hk.trans hf0
    refine ⟨z.snd, ?_⟩
    have hz_eq : (z.snd : B⁺¹) = z := Unitization.ext hfst.symm rfl
    change (gelfandStarTransform B⁺¹) (z.snd : B⁺¹) = f
    rw [hz_eq]
    exact hz

/-- **Non-unital commutative Gelfand–Naimark theorem.** Every non-unital commutative complex
$C^*$-algebra `B` embeds via an isometric `NonUnitalStarAlgHom` onto `{f : C(K, ℂ) | f k₀ = 0}`
for a compact Hausdorff space `K` (`characterSpace ℂ B⁺¹`) and a distinguished point `k₀ : K`. -/
theorem exists_compactSpace_nonUnitalStarAlgHom_isometry_vanishing
    (B : Type u) [NonUnitalCommCStarAlgebra B] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (k₀ : K)
      (Φ : B →⋆ₙₐ[ℂ] C(K, ℂ)), Isometry Φ ∧ Set.range Φ = {f : C(K, ℂ) | f k₀ = 0} :=
  ⟨↥(characterSpace ℂ B⁺¹), inferInstance, inferInstance, inferInstance, unitizationFstCharacter B,
    (gelfandStarTransform B⁺¹).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ B),
    (StarAlgEquiv.isometry (gelfandStarTransform B⁺¹)).comp Unitization.isometry_inr,
    range_nonUnitalGelfand_eq B⟩

/-- **Combined Sherman + Gelfand–Naimark + real self-adjoint representation.** If `{b : B // 0 ≤ b}`
is a compatible lattice, then `B` embeds via an isometric `NonUnitalStarAlgHom` onto
`{f : C(K, ℂ) | f k₀ = 0}` and `selfAdjoint B` maps via an isometric `ℝ`-algebra and lattice
isomorphism onto `{f : C(K, ℝ) | f k₀ = 0}` preserving `≤`, `⊔`, `⊓`, `*`, and `‖·‖`. -/
theorem exists_compactSpace_starRepresentation_of_lattice_nonneg
    {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [instLat : Lattice {b : B // 0 ≤ b}]
    (hlat : instLat.toPartialOrder = Subtype.partialOrder _) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (k₀ : K)
      (Φ : B →⋆ₙₐ[ℂ] C(K, ℂ)) (Ψ : selfAdjoint B →ₗᵢ[ℝ] C(K, ℝ)),
      let _ := nonUnitalCommCStarAlgebraOfLatticeNonneg hlat
      let _ := SelfAdjoint.instLatticeOfNonneg hlat
      Isometry Φ ∧
      Set.range Φ = {f : C(K, ℂ) | f k₀ = 0} ∧
      Set.range Ψ = {f : C(K, ℝ) | f k₀ = 0} ∧
      (∀ x y : selfAdjoint B, x ≤ y ↔ Ψ x ≤ Ψ y) ∧
      (∀ x y : selfAdjoint B, Ψ (x ⊔ y) = Ψ x ⊔ Ψ y) ∧
      (∀ x y : selfAdjoint B, Ψ (x ⊓ y) = Ψ x ⊓ Ψ y) ∧
      (∀ x y : selfAdjoint B, Ψ (x * y) = Ψ x * Ψ y) := by
  let _ := nonUnitalCommCStarAlgebraOfLatticeNonneg hlat
  let _ := SelfAdjoint.instLatticeOfNonneg hlat
  let K : Type u := ↥(characterSpace ℂ B⁺¹)
  let k₀ : K := unitizationFstCharacter B
  let Φ : B →⋆ₙₐ[ℂ] C(K, ℂ) :=
    (gelfandStarTransform B⁺¹).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ B)
  have hΦ_iso : Isometry Φ :=
    (StarAlgEquiv.isometry (gelfandStarTransform B⁺¹)).comp Unitization.isometry_inr
  have hΦ_range : Set.range Φ = {f : C(K, ℂ) | f k₀ = 0} := range_nonUnitalGelfand_eq B
  let Ψ : selfAdjoint B →ₗᵢ[ℝ] C(K, ℝ) :=
    { toFun x := (Φ (x : B)).rclikeToReal
      map_add' x y := by ext ω; simp [AddSubgroup.coe_add, map_add]
      map_smul' r x := by
        ext ω
        rw [ContinuousMap.rclikeToReal_apply, ContinuousMap.coe_smul, Pi.smul_apply,
          ContinuousMap.rclikeToReal_apply, selfAdjoint.val_smul, ← Complex.coe_smul, map_smul]
        simp
      norm_map' x := by
        change ‖(Φ (x : B)).rclikeToReal‖ = ‖x‖
        have hsa : IsSelfAdjoint (Φ (x : B)) :=
          IsSelfAdjoint.map Φ (selfAdjoint.isSelfAdjoint (x := x))
        have hiso := ContinuousMap.isometry_realToRCLike K ℂ
        have hnorm : ‖(Φ (x : B)).rclikeToReal‖ = ‖((Φ (x : B)).rclikeToReal).realToRCLike ℂ‖ :=
          (hiso.norm_map_of_map_zero (by ext ω; simp) _).symm
        rw [hnorm, ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal hsa]
        exact hΦ_iso.norm_map_of_map_zero (map_zero Φ) (x : B) }
  have hΨ_real : ∀ x : selfAdjoint B, (Ψ x).realToRCLike ℂ = Φ (x : B) := fun x ↦
    ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal
      (IsSelfAdjoint.map Φ (selfAdjoint.isSelfAdjoint (x := x)))
  have hΨ_range : Set.range Ψ = {f : C(K, ℝ) | f k₀ = 0} := by
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hf0 ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      have h0 : Φ (x : B) k₀ = 0 := show Φ (x : B) ∈ {g : C(K, ℂ) | g k₀ = 0} from
        hΦ_range ▸ Set.mem_range_self (x : B)
      simp [Ψ, h0]
    · have hf0_c : (f.realToRCLike ℂ) k₀ = 0 := by simp [hf0]
      have hmem : f.realToRCLike ℂ ∈ Set.range Φ := hΦ_range ▸ hf0_c
      obtain ⟨b, hb⟩ := hmem
      have hsa : IsSelfAdjoint b := by
        apply hΦ_iso.injective
        rw [map_star, hb, (ContinuousMap.isSelfAdjoint_realToRCLike (𝕜 := ℂ) (f := f)).star_eq]
      refine ⟨⟨b, hsa⟩, ?_⟩
      change (Φ b).rclikeToReal = f
      rw [hb, ContinuousMap.rclikeToReal_realToRCLike]
  have hΨ_le : ∀ x y : selfAdjoint B, x ≤ y ↔ Ψ x ≤ Ψ y := fun x y ↦ by
    have h1 : x ≤ y ↔ (0 : B) ≤ (y : B) - (x : B) := sub_nonneg.symm
    have h2 : (0 : B) ≤ (y : B) - (x : B) ↔ (0 : B⁺¹) ≤ ((y - x : B) : B⁺¹) :=
      Unitization.inr_nonneg_iff.symm
    have h3 : (0 : B⁺¹) ≤ ((y - x : B) : B⁺¹) ↔ 0 ≤ gelfandStarTransform B⁺¹ ((y - x : B) : B⁺¹) :=
      (OrderIsoClass.map_le_map_iff (gelfandStarTransform B⁺¹) (a := 0)
        (b := ((y - x : B) : B⁺¹))).symm.trans (by simp [map_zero])
    have h4 : 0 ≤ gelfandStarTransform B⁺¹ ((y - x : B) : B⁺¹) ↔ Φ (x : B) ≤ Φ (y : B) := by
      change 0 ≤ Φ ((y : B) - (x : B)) ↔ Φ (x : B) ≤ Φ (y : B); rw [map_sub, sub_nonneg]
    have h5 : Φ (x : B) ≤ Φ (y : B) ↔ Ψ x ≤ Ψ y := by
      rw [← hΨ_real x, ← hΨ_real y, ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hΨ_mem0 : ∀ x : selfAdjoint B, Ψ x k₀ = 0 := fun x ↦
    show Ψ x ∈ {f : C(K, ℝ) | f k₀ = 0} from hΨ_range ▸ Set.mem_range_self x
  have hΨ_sup : ∀ x y : selfAdjoint B, Ψ (x ⊔ y) = Ψ x ⊔ Ψ y := fun x y ↦ by
    obtain ⟨z, hz⟩ := show Ψ x ⊔ Ψ y ∈ Set.range Ψ from
      hΨ_range ▸ (by simp [hΨ_mem0 x, hΨ_mem0 y] : (Ψ x ⊔ Ψ y) k₀ = 0)
    refine le_antisymm ?_
      (sup_le ((hΨ_le x (x ⊔ y)).mp le_sup_left) ((hΨ_le y (x ⊔ y)).mp le_sup_right))
    rw [← hz, ← hΨ_le]
    exact sup_le ((hΨ_le x z).mpr (hz.symm ▸ le_sup_left))
      ((hΨ_le y z).mpr (hz.symm ▸ le_sup_right))
  have hΨ_inf : ∀ x y : selfAdjoint B, Ψ (x ⊓ y) = Ψ x ⊓ Ψ y := fun x y ↦ by
    obtain ⟨z, hz⟩ := show Ψ x ⊓ Ψ y ∈ Set.range Ψ from
      hΨ_range ▸ (by simp [hΨ_mem0 x, hΨ_mem0 y] : (Ψ x ⊓ Ψ y) k₀ = 0)
    refine le_antisymm
      (le_inf ((hΨ_le (x ⊓ y) x).mp inf_le_left) ((hΨ_le (x ⊓ y) y).mp inf_le_right)) ?_
    rw [← hz, ← hΨ_le]
    exact le_inf ((hΨ_le z x).mpr (hz.symm ▸ inf_le_left))
      ((hΨ_le z y).mpr (hz.symm ▸ inf_le_right))
  have hΨ_mul : ∀ x y : selfAdjoint B, Ψ (x * y) = Ψ x * Ψ y := fun x y ↦ by
    apply ContinuousMap.realToRCLike_injective K ℂ
    rw [hΨ_real (x * y), selfAdjoint.val_mul, map_mul, ← hΨ_real x, ← hΨ_real y,
      ContinuousMap.realToRCLike_mul]
  exact ⟨K, inferInstance, inferInstance, inferInstance, k₀, Φ, Ψ, hΦ_iso, hΦ_range, hΨ_range,
    hΨ_le, hΨ_sup, hΨ_inf, hΨ_mul⟩

end GelfandNaimark

section Witnesses

private lemma continuousMap_realToRCLike_zero {K : Type*} [TopologicalSpace K] :
    (0 : C(K, ℝ)).realToRCLike ℂ = 0 := by
  ext x; simp

private lemma continuousMap_le_iff_rclikeToReal {K : Type*} [TopologicalSpace K]
    {f g : {f : C(K, ℂ) // 0 ≤ f}} : f ≤ g ↔ f.1.rclikeToReal ≤ g.1.rclikeToReal := by
  change f.1 ≤ g.1 ↔ f.1.rclikeToReal ≤ g.1.rclikeToReal
  rw [← ContinuousMap.realToRCLike_le_realToRCLike_iff (𝕜 := ℂ),
    ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal f.2.isSelfAdjoint,
    ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal g.2.isSelfAdjoint]

private lemma continuousMap_rclikeToReal_nonneg {K : Type*} [TopologicalSpace K]
    (f : {f : C(K, ℂ) // 0 ≤ f}) : 0 ≤ f.1.rclikeToReal := by
  rw [← ContinuousMap.realToRCLike_le_realToRCLike_iff (𝕜 := ℂ),
    continuousMap_realToRCLike_zero,
    ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal f.2.isSelfAdjoint]
  exact f.2

/-- Inhabitation witness: on `C(K, ℂ)` for any topological space `K`, the positive cone
`{f : C(K, ℂ) // 0 ≤ f}` is a lattice compatible with `Subtype.partialOrder`. -/
@[instance_reducible]
noncomputable def instLatticeNonnegContinuousMap (K : Type*) [TopologicalSpace K] :
    Lattice {f : C(K, ℂ) // 0 ≤ f} where
  toPartialOrder := Subtype.partialOrder _
  sup f g := ⟨(f.1.rclikeToReal ⊔ g.1.rclikeToReal).realToRCLike ℂ,
    by simpa [continuousMap_realToRCLike_zero (K := K)] using
      ContinuousMap.realToRCLike_monotone K ℂ
        (le_sup_of_le_left (continuousMap_rclikeToReal_nonneg f))⟩
  le_sup_left f g := by
    change f.1 ≤ (f.1.rclikeToReal ⊔ g.1.rclikeToReal).realToRCLike ℂ
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal f.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact le_sup_left
  le_sup_right f g := by
    change g.1 ≤ (f.1.rclikeToReal ⊔ g.1.rclikeToReal).realToRCLike ℂ
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal g.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact le_sup_right
  sup_le f g h hfh hgh := by
    change (f.1.rclikeToReal ⊔ g.1.rclikeToReal).realToRCLike ℂ ≤ h.1
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal h.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact sup_le (continuousMap_le_iff_rclikeToReal.mp hfh)
      (continuousMap_le_iff_rclikeToReal.mp hgh)
  inf f g := ⟨(f.1.rclikeToReal ⊓ g.1.rclikeToReal).realToRCLike ℂ,
    by simpa [continuousMap_realToRCLike_zero (K := K)] using
      ContinuousMap.realToRCLike_monotone K ℂ
        (le_inf (continuousMap_rclikeToReal_nonneg f) (continuousMap_rclikeToReal_nonneg g))⟩
  inf_le_left f g := by
    change (f.1.rclikeToReal ⊓ g.1.rclikeToReal).realToRCLike ℂ ≤ f.1
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal f.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact inf_le_left
  inf_le_right f g := by
    change (f.1.rclikeToReal ⊓ g.1.rclikeToReal).realToRCLike ℂ ≤ g.1
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal g.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact inf_le_right
  le_inf f g h hfg hfh := by
    change f.1 ≤ (g.1.rclikeToReal ⊓ h.1.rclikeToReal).realToRCLike ℂ
    rw [← ContinuousMap.IsSelfAdjoint.realToRCLike_rclikeToReal f.2.isSelfAdjoint,
      ContinuousMap.realToRCLike_le_realToRCLike_iff]
    exact le_inf (continuousMap_le_iff_rclikeToReal.mp hfg)
      (continuousMap_le_iff_rclikeToReal.mp hfh)

/-- `CStarAlgebra.instLatticeNonnegContinuousMap` matches `Subtype.partialOrder` definitionally. -/
@[simp]
theorem instLatticeNonnegContinuousMap_toPartialOrder (K : Type*) [TopologicalSpace K] :
    (instLatticeNonnegContinuousMap K).toPartialOrder = Subtype.partialOrder _ :=
  rfl

/-- Sharpness witness: the noncommutative $C^*$-algebra of operators on `EuclideanSpace ℂ (Fin 2)`
admits no compatible lattice structure on its positive cone. -/
theorem not_exists_lattice_nonneg_euclidean_end :
    ¬ ∃ (instLat : Lattice {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // 0 ≤ T}),
      instLat.toPartialOrder = Subtype.partialOrder _ := by
  rintro ⟨instLat, hlat⟩
  let E := EuclideanSpace ℂ (Fin 2)
  let eqv := (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearEquiv
  let S0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun v := ![v 1, 0]
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' c v := by ext i; fin_cases i <;> simp }
  let T0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun v := ![0, v 0]
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' c v := by ext i; fin_cases i <;> simp }
  let S : E →L[ℂ] E := (eqv.symm : (Fin 2 → ℂ) →L[ℂ] E).comp (S0.comp (eqv : E →L[ℂ] (Fin 2 → ℂ)))
  let T : E →L[ℂ] E := (eqv.symm : (Fin 2 → ℂ) →L[ℂ] E).comp (T0.comp (eqv : E →L[ℂ] (Fin 2 → ℂ)))
  have hcomm := mul_comm_of_lattice_nonneg hlat S T
  have hval := congrArg (fun M : E →L[ℂ] E ↦ eqv (M (eqv.symm ![1, 0])) 0) hcomm
  change eqv (S (T (eqv.symm ![1, 0]))) 0 = eqv (T (S (eqv.symm ![1, 0]))) 0 at hval
  have hS : ∀ x, S x = eqv.symm (S0 (eqv x)) := fun _ ↦ rfl
  have hT : ∀ x, T x = eqv.symm (T0 (eqv x)) := fun _ ↦ rfl
  rw [hT, hS] at hval
  simp only [hS, hT, ContinuousLinearEquiv.apply_symm_apply] at hval
  simp [S0, T0] at hval

end Witnesses

end CStarAlgebra
