/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelCodim
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelTensor

/-!
# Standard Bimodules `R_w` and Codimension-2 Splitting

For a root pairing `P : RootPairing ι F M N`, this file constructs the standard graded
`(R, R)`-bimodules `standardBimodule P w` (`R_w` for `w : P.weylGroup`), proves their tensor
multiplication `R_x ⊗_R R_y ≅ R_{x * y}`, computes all graded morphism spaces
`Hom•(R_x, R_y)`, and proves the codimension-2 splitting theorem: every short exact sequence
`0 → R_y(m) → E → R_x(n) → 0` splits whenever `x ≠ y` and `¬ IsReflection (x⁻¹ * y)`.

## Main definitions

* `SoergelBimodule.standardBimodule`: standard bimodule `R_w`.
* `SoergelBimodule.standardBimoduleTensorIso`: `R_x ⊗_R R_y ≅ R_{x * y}`.
* `SoergelBimodule.homStandardBimoduleSelf`: `Hom_0(R_x, R_x(d)) ≃ₗ[F] R^d`.

## Main results

* `SoergelBimodule.hom_standardBimodule_eq_zero_of_ne`: `Hom_0(R_x, R_y(d)) = 0` for `x ≠ y`.
* `SoergelBimodule.split_of_not_isReflection`: codimension-2 splitting of extensions between
  standard bimodules whose ratio is not a Coxeter reflection.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti

universe uι uF uM uN

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

section StandardBimodule

variable (P : RootPairing ι F M N)

/-- The standard bimodule `R_w`: `soergelRing F N` with standard left `R`-action and right
`R`-action twisted by `weylAlgEquiv P w`. -/
noncomputable def standardBimodule (w : P.weylGroup) : GradedRBimodule F N where
  carrier := soergelRing F N
  leftModule := Semiring.toModule
  rightModule :=
    { smul r x := x * weylAlgEquiv P w r
      one_smul x := by change x * weylAlgEquiv P w 1 = x; simp
      mul_smul r s x := by
        change x * weylAlgEquiv P w (r * s) = (x * weylAlgEquiv P w s) * weylAlgEquiv P w r
        rw [map_mul]; ring
      smul_zero r := by change (0 : soergelRing F N) * weylAlgEquiv P w r = 0; simp
      smul_add r x y := by
        change (x + y) * weylAlgEquiv P w r =
          x * weylAlgEquiv P w r + y * weylAlgEquiv P w r
        rw [add_mul]
      add_smul r s x := by
        change x * weylAlgEquiv P w (r + s) =
          x * weylAlgEquiv P w r + x * weylAlgEquiv P w s
        rw [map_add, mul_add]
      zero_smul x := by change x * weylAlgEquiv P w 0 = 0; simp }
  lsmul_rsmul r s x := by
    change r * (x * weylAlgEquiv P w s) = (r * x) * weylAlgEquiv P w s
    ring
  lsmul_algebraMap c x := by
    change algebraMap F (soergelRing F N) c * x = c • x
    rw [Algebra.smul_def]
  rsmul_algebraMap c x := by
    change x * weylAlgEquiv P w (algebraMap F (soergelRing F N) c) = c • x
    rw [AlgEquiv.commutes, mul_comm, Algebra.smul_def]
  grading := soergelInternalGrading F N
  lsmul_mem hr hx := by
    rw [soergelInternalGrading_piece] at hx ⊢
    exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hr hx
  rsmul_mem hr hx := by
    rw [soergelInternalGrading_piece] at hx ⊢
    change _ * weylAlgEquiv P w _ ∈ _
    exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hx
      (weylAlgEquiv_mem_soergelGrading P w hr)

@[simp] theorem standardBimodule_lsmul (w : P.weylGroup) (r x : soergelRing F N) :
    (standardBimodule P w).lsmul r x = r * x := rfl

@[simp] theorem standardBimodule_rsmul (w : P.weylGroup) (x r : soergelRing F N) :
    (standardBimodule P w).rsmul x r = x * weylAlgEquiv P w r := rfl

/-- `R_1 ≅ R`. -/
noncomputable def standardBimoduleOneIso :
    standardBimodule P 1 ≅ regularBimodule F N where
  hom :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' x r := by
        let x' : soergelRing F N := x
        change x' * weylAlgEquiv P 1 r = r * x'
        rw [weylAlgEquiv_one, mul_comm]
      map_piece' hx := hx }
  inv :=
    { toLinearMap := LinearMap.id
      map_lsmul' _ _ := rfl
      map_rsmul' x r := by
        let x' : soergelRing F N := x
        change r * x' = x' * weylAlgEquiv P 1 r
        rw [weylAlgEquiv_one, mul_comm]
      map_piece' hx := hx }
  hom_inv_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

/-- Tensor product of standard bimodules: `R_x ⊗_R R_y ≅ R_{x * y}`. -/
noncomputable def standardBimoduleTensorIso (x y : P.weylGroup) :
    tensorBimodule (standardBimodule P x) (standardBimodule P y) ≅
      standardBimodule P (x * y) := by
  let oneY : standardBimodule P y := (1 : soergelRing F N)
  let fwd : tensorBimodule (standardBimodule P x) (standardBimodule P y) ⟶
      standardBimodule P (x * y) :=
    tensorLift
      { toFun a :=
          { toFun b :=
              let a' : soergelRing F N := a
              let b' : soergelRing F N := b
              a' * weylAlgEquiv P x b'
            map_add' b₁ b₂ := by
              let a' : soergelRing F N := a
              let b₁' : soergelRing F N := b₁
              let b₂' : soergelRing F N := b₂
              change a' * weylAlgEquiv P x (b₁' + b₂') =
                a' * weylAlgEquiv P x b₁' + a' * weylAlgEquiv P x b₂'
              rw [map_add, mul_add]
            map_smul' c b := by
              let a' : soergelRing F N := a
              let b' : soergelRing F N := b
              change a' * weylAlgEquiv P x (c • b') = c • (a' * weylAlgEquiv P x b')
              rw [map_smul, mul_smul_comm] }
        map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
          let a₁' : soergelRing F N := a₁
          let a₂' : soergelRing F N := a₂
          let b' : soergelRing F N := b
          change (a₁' + a₂') * weylAlgEquiv P x b' =
            a₁' * weylAlgEquiv P x b' + a₂' * weylAlgEquiv P x b'
          rw [add_mul]
        map_smul' c a := LinearMap.ext fun b ↦ by
          let a' : soergelRing F N := a
          let b' : soergelRing F N := b
          change (c • a') * weylAlgEquiv P x b' = c • (a' * weylAlgEquiv P x b')
          rw [smul_mul_assoc] }
      (fun a r b ↦ by
        let a' : soergelRing F N := a
        let b' : soergelRing F N := b
        change (a' * weylAlgEquiv P x r) * weylAlgEquiv P x b' =
          a' * weylAlgEquiv P x (r * b')
        rw [map_mul, mul_assoc])
      (fun r a b ↦ by
        let a' : soergelRing F N := a
        let b' : soergelRing F N := b
        change (r * a') * weylAlgEquiv P x b' = r * (a' * weylAlgEquiv P x b')
        ring)
      (fun a b r ↦ by
        let a' : soergelRing F N := a
        let b' : soergelRing F N := b
        change a' * weylAlgEquiv P x (b' * weylAlgEquiv P y r) =
          (a' * weylAlgEquiv P x b') * weylAlgEquiv P (x * y) r
        rw [map_mul, weylAlgEquiv_mul, mul_assoc])
      (fun {p q a b} ha hb ↦ by
        let a' : soergelRing F N := a
        let b' : soergelRing F N := b
        change a' ∈ (soergelInternalGrading F N).piece p at ha
        change b' ∈ (soergelInternalGrading F N).piece q at hb
        rw [soergelInternalGrading_piece] at ha hb
        change a' * weylAlgEquiv P x b' ∈ (soergelInternalGrading F N).piece (p + q)
        rw [soergelInternalGrading_piece]
        exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) ha
          (weylAlgEquiv_mem_soergelGrading P x hb))
  let bwd : standardBimodule P (x * y) ⟶
      tensorBimodule (standardBimodule P x) (standardBimodule P y) :=
    { toLinearMap :=
        { toFun a := tmul (standardBimodule P x) (standardBimodule P y) a oneY
          map_add' a₁ a₂ := tmul_add_left (standardBimodule P x) (standardBimodule P y) a₁ a₂ oneY
          map_smul' c a := tmul_smul_left (standardBimodule P x) (standardBimodule P y) c a oneY }
      map_lsmul' _ _ := rfl
      map_rsmul' a r := by
        let a' : soergelRing F N := a
        have h := tmul_rsmul (standardBimodule P x) (standardBimodule P y) a'
          (weylAlgEquiv P y r) oneY
        have hL : (standardBimodule P x).rsmul a' (weylAlgEquiv P y r) =
            (standardBimodule P (x * y)).rsmul a r := by
          change a' * weylAlgEquiv P x (weylAlgEquiv P y r) = a' * weylAlgEquiv P (x * y) r
          rw [weylAlgEquiv_mul]
        have hR : (standardBimodule P y).lsmul (weylAlgEquiv P y r) oneY =
            (standardBimodule P y).rsmul oneY r := by
          change weylAlgEquiv P y r * 1 = 1 * weylAlgEquiv P y r
          rw [mul_one, one_mul]
        exact (congrArg (fun u ↦ tmul (standardBimodule P x) (standardBimodule P y) u oneY)
            hL.symm).trans
          (h.trans (congrArg (tmul (standardBimodule P x) (standardBimodule P y) a') hR))
      map_piece' {k a} ha := by
        change tmul (standardBimodule P x) (standardBimodule P y) a oneY ∈ _
        have h1 : oneY ∈ (standardBimodule P y).piece 0 := by
          change (1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece 0
          rw [soergelInternalGrading_piece]
          simpa using algebraMap_mem_soergelGrading_zero F N 1
        have h := tmul_mem_piece (standardBimodule P x) (standardBimodule P y) ha h1
        rwa [add_zero] at h }
  refine
    { hom := fwd
      inv := bwd
      hom_inv_id := tensorBimodule_hom_ext fun a b ↦ by
        let b' : soergelRing F N := b
        exact (tmul_rsmul (standardBimodule P x) (standardBimodule P y) a b' oneY).trans
          (congrArg (tmul (standardBimodule P x) (standardBimodule P y) a) (mul_one b'))
      inv_hom_id := GradedRBimoduleHom.hom_ext fun a ↦ by
        let a' : soergelRing F N := a
        exact (congrArg (a' * ·) (map_one (weylAlgEquiv P x))).trans (mul_one a') }

/-- Degree-`d` endomorphisms of a standard bimodule `R_x` identify with `R^d`. -/
noncomputable def homStandardBimoduleSelf (x : P.weylGroup) (d : ℤ) :
    (standardBimodule P x ⟶ (standardBimodule P x).shift d) ≃ₗ[F]
      soergelGrading F N d where
  toFun f :=
    ⟨f (1 : soergelRing F N), by
      have h1 : ((1 : soergelRing F N) : standardBimodule P x) ∈
          (standardBimodule P x).piece 0 := by
        change (1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece 0
        rw [soergelInternalGrading_piece]
        simpa using algebraMap_mem_soergelGrading_zero F N 1
      have hf := f.map_piece h1
      rw [GradedRBimodule.shift_piece, zero_add] at hf
      change (f (1 : soergelRing F N) : soergelRing F N) ∈
        (soergelInternalGrading F N).piece d at hf
      rw [soergelInternalGrading_piece] at hf
      exact hf⟩
  invFun a :=
    { toLinearMap :=
        { toFun r :=
            let r' : soergelRing F N := r
            r' * a.1
          map_add' r s := by
            let r' : soergelRing F N := r
            let s' : soergelRing F N := s
            exact add_mul r' s' a.1
          map_smul' c r := by
            let r' : soergelRing F N := r
            change (c • r') * a.1 = c • (r' * a.1)
            exact smul_mul_assoc c r' a.1 }
      map_lsmul' r s := by
        let s' : soergelRing F N := s
        change (r * s') * a.1 = r * (s' * a.1)
        ring
      map_rsmul' s r := by
        let s' : soergelRing F N := s
        change (s' * weylAlgEquiv P x r) * a.1 = (s' * a.1) * weylAlgEquiv P x r
        ring
      map_piece' {k r} hr := by
        let r' : soergelRing F N := r
        rw [GradedRBimodule.shift_piece]
        change r' ∈ (soergelInternalGrading F N).piece k at hr
        rw [soergelInternalGrading_piece] at hr
        change r' * a.1 ∈ (soergelInternalGrading F N).piece (k + d)
        rw [soergelInternalGrading_piece]
        exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hr a.2 }
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := GradedRBimoduleHom.hom_ext fun r ↦ by
    let toX : soergelRing F N → standardBimodule P x := fun a ↦ a
    let r' : soergelRing F N := r
    let f1 : soergelRing F N := f (toX 1)
    change r' * f1 = f (toX r')
    exact ((f.map_lsmul' r' (toX 1)).symm.trans
      (congrArg (fun u ↦ (f (toX u) : soergelRing F N)) (mul_one r')))
  right_inv a := Subtype.ext (one_mul a.1)

/-- There are no nonzero graded bimodule morphisms between distinct standard bimodules `R_x`
and `R_y(d)`. -/
theorem hom_standardBimodule_eq_zero_of_ne {x y : P.weylGroup} (hxy : x ≠ y)
    (d : ℤ) (f : standardBimodule P x ⟶ (standardBimodule P y).shift d) : f = 0 := by
  have hact : weylCoweightEquiv P (y * x⁻¹) ≠ LinearEquiv.refl F N := by
    intro h
    have heq1 : weylCoweightEquiv P (y * x⁻¹) = weylCoweightEquiv P 1 :=
      LinearEquiv.ext fun v ↦ by rw [h, LinearEquiv.refl_apply, weylCoweightEquiv_one]
    have hinj := weylCoweightEquiv_injective P heq1
    exact hxy (eq_of_mul_inv_eq_one hinj).symm
  have hex : ∃ n : N, weylCoweightEquiv P (y * x⁻¹) n ≠ n := by
    by_contra hall
    push Not at hall
    exact hact (LinearEquiv.ext hall)
  obtain ⟨n, hn⟩ := hex
  let toX : soergelRing F N → standardBimodule P x := fun a ↦ a
  set r : soergelRing F N := SymmetricAlgebra.ι F N n
  let f1 : soergelRing F N := f (toX 1)
  let fr : soergelRing F N := f (toX r)
  have hmul : (r - weylAlgEquiv P (y * x⁻¹) r) * f1 = 0 := by
    have h1' : fr = r * f1 :=
      (congrArg (fun u ↦ (f (toX u) : soergelRing F N)) (mul_one r)).symm.trans
        (f.map_lsmul' r (toX 1))
    have h2' : fr = f1 * weylAlgEquiv P (y * x⁻¹) r := by
      have hxx : (1 : soergelRing F N) * weylAlgEquiv P x (weylAlgEquiv P x⁻¹ r) = r := by
        rw [one_mul, ← weylAlgEquiv_mul, mul_inv_cancel, weylAlgEquiv_one]
      have h2a : (f (toX ((1 : soergelRing F N) * weylAlgEquiv P x (weylAlgEquiv P x⁻¹ r))) :
          soergelRing F N) = f1 * weylAlgEquiv P y (weylAlgEquiv P x⁻¹ r) :=
        f.map_rsmul' (toX 1) (weylAlgEquiv P x⁻¹ r)
      rw [hxx, ← weylAlgEquiv_mul] at h2a
      exact h2a
    rw [sub_mul, ← h1', mul_comm (weylAlgEquiv P (y * x⁻¹) r), ← h2', sub_self]
  have hne0 : r - weylAlgEquiv P (y * x⁻¹) r ≠ 0 := by
    intro h0
    have heq : SymmetricAlgebra.ι F N n =
        SymmetricAlgebra.ι F N (weylCoweightEquiv P (y * x⁻¹) n) := by
      rw [← weylAlgEquiv_ι]
      exact sub_eq_zero.mp h0
    exact hn (SymmetricAlgebra.ι_injective F N heq).symm
  have hf1 : f1 = 0 := (mul_eq_zero.mp hmul).resolve_left hne0
  apply GradedRBimoduleHom.hom_ext
  intro s
  let s' : soergelRing F N := s
  change (f (toX s') : soergelRing F N) = 0
  exact (congrArg (fun u ↦ (f (toX u) : soergelRing F N)) (mul_one s')).symm.trans
    ((f.map_lsmul' s' (toX 1)).trans (by change s' * f1 = 0; rw [hf1, mul_zero]))

/-- **Codimension-2 splitting theorem**: if `x ≠ y` and `x⁻¹ * y` is not a Coxeter reflection,
then every short exact sequence `0 → R_y(m) → E → R_x(n) → 0` of graded `(R, R)`-bimodules
splits. -/
theorem split_of_not_isReflection [CharZero F] [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {x y : P.weylGroup} (hxy : x ≠ y)
    (hrefl : ¬ (weylCoxeterSystem P b).IsReflection (x⁻¹ * y))
    {E : GradedRBimodule F N} {m n : ℤ}
    (ιE : (standardBimodule P y).shift m ⟶ E)
    (πE : E ⟶ (standardBimodule P x).shift n)
    (hι : Function.Injective ιE) (hπ : Function.Surjective πE)
    (hexact : ∀ e : E, πE e = 0 ↔ e ∈ Set.range ιE) :
    ∃ s : (standardBimodule P x).shift n ⟶ E, s ≫ πE = 𝟙 _ := by
  let oneX : (standardBimodule P x).shift n := (1 : soergelRing F N)
  let toY : soergelRing F N → (standardBimodule P y).shift m := fun a ↦ a
  have h1mem : oneX ∈ ((standardBimodule P x).shift n).grading.piece (-n) := by
    change oneX ∈ ((standardBimodule P x).shift n).piece (-n)
    rw [GradedRBimodule.shift_piece]
    change (1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece (-n + n)
    rw [neg_add_cancel, soergelInternalGrading_piece]
    simpa using algebraMap_mem_soergelGrading_zero F N 1
  obtain ⟨e₀, he₀⟩ := hπ oneX
  let e : E := DirectSum.decompose E.grading.piece e₀ (-n)
  have he_piece : e ∈ E.piece (-n) := (DirectSum.decompose E.grading.piece e₀ (-n)).2
  have hπe : πE e = oneX := by
    have hdec := πE.isHomogeneous.map_decompose (-n) e₀
    rw [add_zero] at hdec
    change πE e =
      (DirectSum.decompose ((standardBimodule P x).shift n).grading.piece (πE e₀) (-n) : _) at hdec
    rw [hdec, he₀]
    exact DirectSum.decompose_of_mem_same ((standardBimodule P x).shift n).grading.piece h1mem
  have hφ_exists : ∀ r : soergelRing F N,
      ∃ a : soergelRing F N, E.rsmul e r - E.lsmul (weylAlgEquiv P x r) e = ιE (toY a) := by
    intro r
    have h0 : πE (E.rsmul e r - E.lsmul (weylAlgEquiv P x r) e) = 0 := by
      rw [πE.map_sub, πE.map_rsmul, πE.map_lsmul, hπe]
      change (1 : soergelRing F N) * weylAlgEquiv P x r - weylAlgEquiv P x r * 1 = 0
      ring
    obtain ⟨a, ha⟩ := (hexact _).mp h0
    exact ⟨a, ha.symm⟩
  choose φ hφ using hφ_exists
  have hcomm : ∀ r s : soergelRing F N,
      (weylAlgEquiv P x r - weylAlgEquiv P y r) * φ s =
        (weylAlgEquiv P x s - weylAlgEquiv P y s) * φ r := by
    intro r s
    have hEr : E.rsmul e r = E.lsmul (weylAlgEquiv P x r) e + ιE (toY (φ r)) :=
      eq_add_of_sub_eq' (hφ r)
    have hEs : E.rsmul e s = E.lsmul (weylAlgEquiv P x s) e + ιE (toY (φ s)) :=
      eq_add_of_sub_eq' (hφ s)
    have h1 : E.rsmul (E.rsmul e r) s =
        E.lsmul (weylAlgEquiv P x r * weylAlgEquiv P x s) e +
          ιE (toY (weylAlgEquiv P x r * φ s + φ r * weylAlgEquiv P y s)) := by
      rw [hEr, E.rsmul_add, ← E.lsmul_rsmul_comm, hEs, E.lsmul_add, ← E.lsmul_mul, add_assoc]
      congr 1
      have hl : E.lsmul (weylAlgEquiv P x r) (ιE (toY (φ s))) =
          ιE (toY (weylAlgEquiv P x r * φ s)) :=
        (ιE.map_lsmul' (weylAlgEquiv P x r) (toY (φ s))).symm
      have hr : E.rsmul (ιE (toY (φ r))) s =
          ιE (toY (φ r * weylAlgEquiv P y s)) :=
        (ιE.map_rsmul' (toY (φ r)) s).symm
      rw [hl, hr, ← ιE.map_add]
      rfl
    have h2 : E.rsmul (E.rsmul e s) r =
        E.lsmul (weylAlgEquiv P x s * weylAlgEquiv P x r) e +
          ιE (toY (weylAlgEquiv P x s * φ r + φ s * weylAlgEquiv P y r)) := by
      rw [hEs, E.rsmul_add, ← E.lsmul_rsmul_comm, hEr, E.lsmul_add, ← E.lsmul_mul, add_assoc]
      congr 1
      have hl : E.lsmul (weylAlgEquiv P x s) (ιE (toY (φ r))) =
          ιE (toY (weylAlgEquiv P x s * φ r)) :=
        (ιE.map_lsmul' (weylAlgEquiv P x s) (toY (φ r))).symm
      have hr : E.rsmul (ιE (toY (φ s))) r =
          ιE (toY (φ s * weylAlgEquiv P y r)) :=
        (ιE.map_rsmul' (toY (φ s)) r).symm
      rw [hl, hr, ← ιE.map_add]
      rfl
    have heq : E.rsmul (E.rsmul e r) s = E.rsmul (E.rsmul e s) r := by
      rw [← E.rsmul_mul, ← E.rsmul_mul, mul_comm r s]
    rw [h1, h2, mul_comm (weylAlgEquiv P x s)] at heq
    have hιeq : weylAlgEquiv P x r * φ s + φ r * weylAlgEquiv P y s =
        weylAlgEquiv P x s * φ r + φ s * weylAlgEquiv P y r := hι (add_left_cancel heq)
    linear_combination hιeq
  obtain ⟨u₁, u₂, hli⟩ := exists_linearIndependent_sub_weylCoweightEquiv P b hxy hrefl
  set r₁ : soergelRing F N := SymmetricAlgebra.ι F N u₁
  set r₂ : soergelRing F N := SymmetricAlgebra.ι F N u₂
  set v₁ : N := weylCoweightEquiv P x u₁ - weylCoweightEquiv P y u₁
  set v₂ : N := weylCoweightEquiv P x u₂ - weylCoweightEquiv P y u₂
  have hv₁ : weylAlgEquiv P x r₁ - weylAlgEquiv P y r₁ = SymmetricAlgebra.ι F N v₁ := by
    simp [r₁, v₁, weylAlgEquiv_ι, map_sub]
  have hv₂ : weylAlgEquiv P x r₂ - weylAlgEquiv P y r₂ = SymmetricAlgebra.ι F N v₂ := by
    simp [r₂, v₂, weylAlgEquiv_ι, map_sub]
  have hdiv_eq : SymmetricAlgebra.ι F N v₁ * φ r₂ = SymmetricAlgebra.ι F N v₂ * φ r₁ := by
    rw [← hv₁, ← hv₂]
    exact hcomm r₁ r₂
  have hdvd : SymmetricAlgebra.ι F N v₁ ∣ φ r₁ := by
    have hmul_dvd : SymmetricAlgebra.ι F N v₁ ∣ SymmetricAlgebra.ι F N v₂ * φ r₁ :=
      ⟨φ r₂, hdiv_eq.symm⟩
    exact (dvd_mul_iff_of_linearIndependent_ι F N hli (φ r₁)).mp hmul_dvd
  obtain ⟨q, hq⟩ := hdvd
  have hφr₁_piece : toY (φ r₁) ∈ ((standardBimodule P y).shift m).piece (-n + 2) := by
    have hr₁_deg : r₁ ∈ soergelGrading F N 2 := ι_mem_soergelGrading_two F N u₁
    have hE_deg : ιE (toY (φ r₁)) ∈ E.grading.piece (-n + 2) := by
      change ιE (toY (φ r₁)) ∈ E.piece (-n + 2)
      rw [← hφ r₁]
      refine Submodule.sub_mem _ (E.rsmul_mem hr₁_deg he_piece) ?_
      rw [add_comm]
      exact E.lsmul_mem (weylAlgEquiv_mem_soergelGrading P x hr₁_deg) he_piece
    have hcomp : ∀ d : ℤ, d ≠ -n + 2 →
        (DirectSum.decompose ((standardBimodule P y).shift m).grading.piece (toY (φ r₁)) d :
          ((standardBimodule P y).shift m)) = 0 := by
      intro d hd
      apply hι
      rw [ιE.map_zero]
      have hdec := ιE.isHomogeneous.map_decompose d (toY (φ r₁))
      rw [add_zero] at hdec
      change ιE _ = (DirectSum.decompose E.grading.piece (ιE (toY (φ r₁))) d : E) at hdec
      rw [hdec]
      exact DirectSum.decompose_of_mem_ne E.grading.piece hE_deg (Ne.symm hd)
    classical
    have hsum := DirectSum.sum_support_decompose
      ((standardBimodule P y).shift m).grading.piece (toY (φ r₁))
    rw [← hsum]
    by_cases hmem : -n + 2 ∈
        (DirectSum.decompose ((standardBimodule P y).shift m).grading.piece (toY (φ r₁))).support
    · rw [Finset.sum_eq_single (-n + 2) (fun d _ hd ↦ hcomp d hd) (fun h ↦ absurd hmem h)]
      exact (DirectSum.decompose ((standardBimodule P y).shift m).grading.piece
        (toY (φ r₁)) (-n + 2)).2
    · rw [Finset.sum_eq_zero fun d hd ↦ hcomp d (fun h ↦ hmem (h ▸ hd))]
      exact Submodule.zero_mem _
  let q₀ : soergelRing F N :=
    (DirectSum.decompose (soergelInternalGrading F N).piece q (-n + m) : soergelRing F N)
  have hq₀_piece : toY q₀ ∈ ((standardBimodule P y).shift m).piece (-n) := by
    rw [GradedRBimodule.shift_piece]
    exact (DirectSum.decompose (soergelInternalGrading F N).piece q (-n + m)).2
  have hv₁_ne : SymmetricAlgebra.ι F N v₁ ≠ 0 := by
    intro h0
    have hv10 : v₁ = 0 := SymmetricAlgebra.ι_injective F N (by simpa using h0)
    have hli0 := hli.ne_zero (0 : Fin 2)
    exact hli0 hv10
  have hq_eq : q = q₀ := by
    have hv₁_deg : SymmetricAlgebra.ι F N v₁ ∈ soergelGrading F N 2 :=
      ι_mem_soergelGrading_two F N v₁
    have hφ_deg : φ r₁ ∈ (soergelInternalGrading F N).piece (-n + m + 2) := by
      rw [GradedRBimodule.shift_piece] at hφr₁_piece
      change φ r₁ ∈ (soergelInternalGrading F N).piece (-n + 2 + m) at hφr₁_piece
      rwa [show -n + m + 2 = -n + 2 + m by omega]
    have hmul_comp : ∀ d : ℤ, d ≠ -n + m →
        (DirectSum.decompose (soergelInternalGrading F N).piece q d : soergelRing F N) = 0 := by
      intro d hd
      have hdec_mul : SymmetricAlgebra.ι F N v₁ *
          (DirectSum.decompose (soergelInternalGrading F N).piece q d : soergelRing F N) =
          (DirectSum.decompose (soergelInternalGrading F N).piece
            (SymmetricAlgebra.ι F N v₁ * q) (d + 2) : soergelRing F N) := by
        let mulL : soergelRing F N →ₗ[F] soergelRing F N :=
          LinearMap.mulLeft F (SymmetricAlgebra.ι F N v₁)
        have hhom : TauCeti.LinearMap.IsHomogeneous mulL
            (soergelInternalGrading F N).piece (soergelInternalGrading F N).piece 2 := by
          rw [TauCeti.LinearMap.isHomogeneous_def]
          intro p a ha
          rw [soergelInternalGrading_piece] at ha ⊢
          change SymmetricAlgebra.ι F N v₁ * a ∈ soergelGrading F N (p + 2)
          rw [add_comm]
          exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hv₁_deg ha
        exact hhom.map_decompose d q
      rw [← hq] at hdec_mul
      have hzero : (DirectSum.decompose (soergelInternalGrading F N).piece (φ r₁) (d + 2) :
          soergelRing F N) = 0 :=
        DirectSum.decompose_of_mem_ne (soergelInternalGrading F N).piece hφ_deg (by omega)
      rw [hzero] at hdec_mul
      exact (mul_eq_zero.mp hdec_mul).resolve_left hv₁_ne
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose (soergelInternalGrading F N).piece q]
    by_cases hmem : -n + m ∈
        (DirectSum.decompose (soergelInternalGrading F N).piece q).support
    · exact Finset.sum_eq_single (-n + m) (fun d _ hd ↦ hmul_comp d hd) (fun h ↦ absurd hmem h)
    · rw [Finset.sum_eq_zero fun d hd ↦ hmul_comp d (fun h ↦ hmem (h ▸ hd))]
      have h0 : DirectSum.decompose (soergelInternalGrading F N).piece q (-n + m) = 0 := by
        by_contra hne
        exact hmem (DFinsupp.mem_support_iff.mpr hne)
      change 0 = (DirectSum.decompose (soergelInternalGrading F N).piece q (-n + m) :
        soergelRing F N)
      rw [h0]; rfl
  let e' : E := e + ιE (toY q₀)
  have he'_piece : e' ∈ E.piece (-n) := Submodule.add_mem _ he_piece (ιE.map_piece hq₀_piece)
  have hπe' : πE e' = oneX := by
    have h0 : πE (ιE (toY q₀)) = 0 := (hexact _).mpr ⟨toY q₀, rfl⟩
    rw [πE.map_add, hπe, h0, add_zero]
  have he'_rsmul : ∀ s : soergelRing F N, E.rsmul e' s = E.lsmul (weylAlgEquiv P x s) e' := by
    intro s
    have hrel : φ s = (weylAlgEquiv P x s - weylAlgEquiv P y s) * q₀ := by
      have h1 := hcomm r₁ s
      rw [hv₁, hq, hq_eq] at h1
      have h2 : SymmetricAlgebra.ι F N v₁ *
          (φ s - (weylAlgEquiv P x s - weylAlgEquiv P y s) * q₀) = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hv₁_ne)
    have hEs : E.rsmul e s = E.lsmul (weylAlgEquiv P x s) e + ιE (toY (φ s)) :=
      eq_add_of_sub_eq' (hφ s)
    calc
      E.rsmul e' s = E.rsmul e s + E.rsmul (ιE (toY q₀)) s := E.rsmul_add e (ιE (toY q₀)) s
      _ = E.lsmul (weylAlgEquiv P x s) e + ιE (toY (φ s)) +
            ιE (toY (q₀ * weylAlgEquiv P y s)) := by
          rw [hEs, ← ιE.map_rsmul]; rfl
      _ = E.lsmul (weylAlgEquiv P x s) e + ιE (toY (weylAlgEquiv P x s * q₀)) := by
          rw [add_assoc, ← ιE.map_add]
          congr 2
          change φ s + q₀ * weylAlgEquiv P y s = weylAlgEquiv P x s * q₀
          rw [hrel]; ring
      _ = E.lsmul (weylAlgEquiv P x s) e + E.lsmul (weylAlgEquiv P x s) (ιE (toY q₀)) := by
          rw [← ιE.map_lsmul]; rfl
      _ = E.lsmul (weylAlgEquiv P x s) e' := (E.lsmul_add _ _ _).symm
  refine ⟨
    { toLinearMap :=
        { toFun r := E.lsmul r e'
          map_add' r s := E.add_lsmul r s e'
          map_smul' c r := E.lsmul_smul c r e' }
      map_lsmul' r s := E.lsmul_mul r s e'
      map_rsmul' s r := by
        let s' : soergelRing F N := s
        change E.lsmul (s' * weylAlgEquiv P x r) e' = E.rsmul (E.lsmul s' e') r
        rw [E.lsmul_mul, ← E.lsmul_rsmul_comm, he'_rsmul]
      map_piece' {k r} hr := by
        let r' : soergelRing F N := r
        rw [GradedRBimodule.shift_piece] at hr
        change r' ∈ (soergelInternalGrading F N).piece (k + n) at hr
        rw [soergelInternalGrading_piece] at hr
        have h := E.lsmul_mem hr he'_piece
        rwa [show k + n + -n = k by omega] at h }, ?_⟩
  apply GradedRBimoduleHom.hom_ext
  intro r
  let r' : soergelRing F N := r
  simp only [GradedRBimoduleHom.comp_apply, GradedRBimoduleHom.id_apply]
  change πE (E.lsmul r' e') = r
  rw [πE.map_lsmul, hπe']
  exact mul_one r'

end StandardBimodule

end SoergelBimodule
