module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IdealColength

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Weak-Transform Colength Drop on Affine Charts of a Surface Point Blowup

This module establishes the local blowup colength inequality for Zariski's 1938 surface
principalization: for a 2-dimensional regular local ring `(A, 𝔪 = (x, y))` and an `𝔪`-primary
ideal `I'` of order `m = ord_𝔪(I')`, the weak transforms `I'_x` on `B_x = A[𝔪/x]` and `I'_y` on
`B_y = A[𝔪/y]` satisfy

`∑_{P ∈ V(I'_x)} ℓ((B_x)_P / I'_x (B_x)_P) + ℓ((B_y)_{M_∞} / I'_y (B_y)_{M_∞}) < ℓ_A(A / I')`,

where `M_∞ = (y, x/y)` is the unique point of the exceptional fibre outside the `x`-chart.
-/

public section

universe u

open IsLocalRing Polynomial TauCeti.Localization

namespace AlgebraicGeometry

noncomputable section

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- Restricting scalars along `R → S` can only increase (or preserve) module length. -/
theorem length_restrictScalars_le (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] :
    Module.length S M ≤ Module.length R M := by
  rw [Module.length, Module.length]
  have hmono : StrictMono (Submodule.restrictScalars R : Submodule S M → Submodule R M) := by
    intro P Q hPQ
    exact lt_of_le_of_ne (fun x hx ↦ hPQ.le hx) fun heq ↦
      hPQ.ne (SetLike.ext fun x ↦ SetLike.ext_iff.mp heq x)
  have hkr := Order.krullDim_le_of_strictMono _ hmono
  rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
  exact hkr

/-- The local quotient length `ℓ_{R_P}(R_P / I R_P)` of an ideal `I` at a prime `P` of `R`. -/
def localQuotientLength {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P)))

/-- Unfolding lemma for `localQuotientLength`. -/
theorem localQuotientLength_eq {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime] :
    localQuotientLength I P =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  rfl

/-- At `I = ⊤`, `localQuotientLength ⊤ P = 0`. -/
@[simp]
theorem localQuotientLength_top {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    localQuotientLength (⊤ : Ideal R) P = 0 := by
  rw [localQuotientLength, Ideal.map_top, Module.length_eq_zero_iff]
  infer_instance

/-- Monotonicity of ideal powers. -/
private lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

/-- If `b ∈ I` and `(u - b)^N ∈ I`, then `u^N ∈ I`. -/
private lemma pow_mem_of_sub_pow_mem {R : Type*} [CommRing R] {I : Ideal R}
    {u b : R} {N : ℕ} (hb : b ∈ I) (hsub : (u - b) ^ N ∈ I) : u ^ N ∈ I := by
  have hexp : u ^ N = (u - b + b) ^ N := by ring
  rw [hexp, add_pow]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases eq_or_ne i N with rfl | hne
  · simp [hsub]
  · obtain ⟨k, hk⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hiN hne))
    rw [hk, pow_succ]
    exact I.mul_mem_right _ (I.mul_mem_left _ (I.mul_mem_left _ hb))

/-- The weak transform of an ideal `I'` of order `m` on the `x`-chart `B = A[𝔪/x]`. -/
def weakTransform (x : A) (I' : Ideal A) (m : ℕ) :
    Ideal ((maximalIdeal A).affineBlowup x (Localization.Away x)) :=
  let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
  { carrier := {b : B | algebraMap A B x ^ m * b ∈ I'.map (algebraMap A B)}
    add_mem' := fun {b₁ b₂} h₁ h₂ ↦ by
      change algebraMap A B x ^ m * (b₁ + b₂) ∈ I'.map (algebraMap A B)
      rw [mul_add]; exact Ideal.add_mem _ h₁ h₂
    zero_mem' := by
      change algebraMap A B x ^ m * 0 ∈ I'.map (algebraMap A B)
      rw [mul_zero]; exact Ideal.zero_mem _
    smul_mem' := fun r {b} hb ↦ by
      change algebraMap A B x ^ m * (r * b) ∈ I'.map (algebraMap A B)
      rw [mul_left_comm]; exact Ideal.mul_mem_left _ r hb }

/-- Membership characterization for `weakTransform`. -/
@[simp]
theorem mem_weakTransform {x : A} {I' : Ideal A} {m : ℕ}
    {b : (maximalIdeal A).affineBlowup x (Localization.Away x)} :
    b ∈ weakTransform x I' m ↔
      algebraMap A ((maximalIdeal A).affineBlowup x (Localization.Away x)) x ^ m * b ∈
        I'.map (algebraMap A ((maximalIdeal A).affineBlowup x (Localization.Away x))) :=
  Iff.rfl

/-- On `B = A[𝔪/x]` for `𝔪 = (x, y)`, `B` is generated as an `A`-algebra by `y/x`. -/
private lemma aeval_divBy_surj {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    Function.Surjective (Polynomial.aeval (R := A)
      (⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩ : B)) := by
  intro B hym z
  let t : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have hval : (Polynomial.aeval (R := A) t).range.map B.val = B := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, -, rfl⟩; exact w.2
    · have hB_eq : B = Algebra.adjoin A ((fun w ↦ (divBy w x : Localization.Away x)) '' {x, y}) :=
        Ideal.affineBlowup_eq_adjoin_of_span_eq (a := x) (S := Localization.Away x) hxy
      calc B = Algebra.adjoin A ((fun w ↦ (divBy w x : Localization.Away x)) '' {x, y}) := hB_eq
        _ ≤ (Polynomial.aeval (R := A) t).range.map B.val := by
            rw [Algebra.adjoin_le_iff]
            rintro _ ⟨w, hw | hw, rfl⟩
            · rw [hw]
              refine ⟨1, ⟨Polynomial.C 1, by simp⟩, ?_⟩
              change (1 : Localization.Away x) = divBy x x
              exact (IsLocalization.Away.algebraMap_isUnit x).mul_left_cancel
                (by rw [mul_one, algebraMap_mul_divBy])
            · rw [hw]
              exact ⟨t, ⟨Polynomial.X, by simp⟩, rfl⟩
  have hz : (z : Localization.Away x) ∈ (Polynomial.aeval (R := A) t).range.map B.val := by
    rw [hval]; exact z.2
  obtain ⟨u, ⟨p, hp⟩, huz⟩ := hz
  exact ⟨p, hp.trans (Subtype.ext huz)⟩

/-- On the `x`-chart `B = A[𝔪/x]`, `I'.map (algebraMap A B) = (x^m) * weakTransform x I' m`
whenever `I' ≤ 𝔪^m`. -/
theorem map_eq_span_pow_mul_weakTransform {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A} {m : ℕ}
    (hIle : I' ≤ maximalIdeal A ^ m) :
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    I'.map (algebraMap A B) = Ideal.span {algebraMap A B x ^ m} * weakTransform x I' m := by
  intro B
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let t : B := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have hyt : algebraMap A B y = algebraMap A B x * t := by
    ext
    change algebraMap A (Localization.Away x) y =
      algebraMap A (Localization.Away x) x * divBy y x
    rw [algebraMap_mul_divBy]
  have hmap_max : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.span {algebraMap A B x} := by
    rw [← hxy, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨w, hw | hw, rfl⟩
    · rw [hw]; exact Ideal.mem_span_singleton_self _
    · rw [hw, hyt]; exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
  have hI_le_pow : I'.map (algebraMap A B) ≤ Ideal.span {algebraMap A B x ^ m} := by
    calc I'.map (algebraMap A B)
        ≤ (maximalIdeal A ^ m).map (algebraMap A B) := Ideal.map_mono hIle
      _ = ((maximalIdeal A).map (algebraMap A B)) ^ m := Ideal.map_pow _ _ _
      _ ≤ Ideal.span {algebraMap A B x} ^ m := ideal_pow_mono hmap_max m
      _ = Ideal.span {algebraMap A B x ^ m} := Ideal.span_singleton_pow _ _
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hI_le_pow hz)
    have hb_mem : b ∈ weakTransform x I' m := by
      change algebraMap A B x ^ m * b ∈ I'.map (algebraMap A B)
      rwa [mul_comm, hb]
    have hmul : algebraMap A B x ^ m * b ∈
        Ideal.span {algebraMap A B x ^ m} * weakTransform x I' m :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb_mem
    have hzeq : z = algebraMap A B x ^ m * b := by rw [← hb, mul_comm]
    rwa [hzeq]
  · rw [Ideal.mul_le]
    intro r hr b hb
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have hb' : algebraMap A B x ^ m * b ∈ I'.map (algebraMap A B) := hb
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ q hb'

/-- In a ring `R`, if `P` is a maximal ideal and `I` is an ideal of `R_P` containing `(P R_P)^e`,
then the composite `R → R_P → R_P / I` is surjective. -/
private lemma surjective_mk_comp_algebraMap_atPrime_of_pow_le {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsMaximal] {I : Ideal (Localization.AtPrime P)} {e : ℕ}
    (he : (P.map (algebraMap R (Localization.AtPrime P))) ^ e ≤ I) :
    Function.Surjective
      ((Ideal.Quotient.mk I).comp (algebraMap R (Localization.AtPrime P))) := by
  intro q
  induction q using Submodule.Quotient.induction_on with | _ z =>
    obtain ⟨⟨a, ⟨s, hsP⟩⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
    have htop : Ideal.span {s} ⊔ P = ⊤ := by
      by_contra hne
      have heq := Ideal.IsMaximal.eq_of_le ‹P.IsMaximal› hne le_sup_right
      exact hsP (heq.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self s))
    have h1mem : (1 : R) ∈ Ideal.span {s} ⊔ P := htop ▸ trivial
    obtain ⟨u, hu, w, hwP, huw⟩ := Submodule.mem_sup.mp h1mem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    let invS : R := c * ∑ i ∈ Finset.range e, w ^ i
    have hcs : c * s = 1 - w := by linear_combination huw
    have hinv : invS * s - 1 = -(w ^ e) := by
      dsimp only [invS]
      have hgeom : (1 - w) * ∑ i ∈ Finset.range e, w ^ i = 1 - w ^ e := by
        have h := geom_sum_mul_neg w e
        linear_combination h
      calc c * (∑ i ∈ Finset.range e, w ^ i) * s - 1
          = (c * s) * (∑ i ∈ Finset.range e, w ^ i) - 1 := by ring
        _ = (1 - w) * (∑ i ∈ Finset.range e, w ^ i) - 1 := by rw [hcs]
        _ = (1 - w ^ e) - 1 := by rw [hgeom]
        _ = -(w ^ e) := by ring
    refine ⟨a * invS, ?_⟩
    change Ideal.Quotient.mk I (algebraMap R (Localization.AtPrime P) (a * invS)) =
      Ideal.Quotient.mk I z
    rw [Ideal.Quotient.eq]
    have hwe : algebraMap R (Localization.AtPrime P) (w ^ e) ∈ I := by
      rw [map_pow]
      exact he (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hwP) e)
    have hs_unit : IsUnit (algebraMap R (Localization.AtPrime P) s) :=
      IsLocalization.map_units (Localization.AtPrime P) ⟨s, hsP⟩
    have hdiff : algebraMap R (Localization.AtPrime P) (a * invS) - z =
        -(algebraMap R (Localization.AtPrime P) (w ^ e) * z) := by
      apply hs_unit.mul_right_cancel
      have h1 : algebraMap R (Localization.AtPrime P) (invS * s - 1) =
          -(algebraMap R (Localization.AtPrime P) (w ^ e)) := by
        rw [hinv, map_neg]
      rw [sub_mul, map_mul, mul_assoc, ← map_mul, hzs]
      calc algebraMap R (Localization.AtPrime P) a *
              algebraMap R (Localization.AtPrime P) (invS * s) -
            algebraMap R (Localization.AtPrime P) a
          = algebraMap R (Localization.AtPrime P) a *
              algebraMap R (Localization.AtPrime P) (invS * s - 1) := by
                rw [map_sub, map_one]; ring
        _ = algebraMap R (Localization.AtPrime P) a *
              (-(algebraMap R (Localization.AtPrime P) (w ^ e))) := by rw [h1]
        _ = -(algebraMap R (Localization.AtPrime P) (w ^ e) *
              algebraMap R (Localization.AtPrime P) a) := by ring
        _ = -(algebraMap R (Localization.AtPrime P) (w ^ e) *
              (z * algebraMap R (Localization.AtPrime P) s)) := by rw [hzs]
        _ = -(algebraMap R (Localization.AtPrime P) (w ^ e) * z) *
              algebraMap R (Localization.AtPrime P) s := by ring
    rw [hdiff]
    exact I.neg_mem (Ideal.mul_mem_right z I hwe)

/-- The infinity point `M_∞ = (y, x/y)` on the `y`-chart `B_y = A[𝔪/y]`. -/
def infinityIdeal {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A) :
    Ideal ((maximalIdeal A).affineBlowup y (Localization.Away y)) :=
  let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
  let hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  Ideal.span {algebraMap A By y, (⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩ : By)}

/-- Explicit generator description of `infinityIdeal hxy`. -/
theorem infinityIdeal_eq_span {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A) :
    let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
    let hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    infinityIdeal hxy =
      Ideal.span {algebraMap A By y, (⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩ : By)} := by
  rfl

/-- The infinity ideal `M_∞ = (y, x/y)` on the `y`-chart `B_y = A[𝔪/y]` is maximal. -/
theorem isMaximal_infinityIdeal (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) :
    (infinityIdeal hxy).IsMaximal := by
  let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let s : By := ⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩
  change (Ideal.span {algebraMap A By y, s} : Ideal By).IsMaximal
  have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let e := affineBlowupQuotSpanEquivPolynomial hdim hyx
  let qy : By →+* Polynomial (ResidueField A) :=
    e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap A By y}))
  have hX : qy s = Polynomial.X := affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hyx
  have hker : (Ideal.span {algebraMap A By y, s} : Ideal By) =
      (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).comap qy := by
    ext b
    rw [Ideal.mem_comap]
    constructor
    · intro hb
      have hle : (Ideal.span {algebraMap A By y, s} : Ideal By) ≤
          (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).comap qy := by
        rw [Ideal.span_le]
        rintro z (hz | hz)
        · rw [hz]
          change qy (algebraMap A By y) ∈ Ideal.span {Polynomial.X}
          have h0 : qy (algebraMap A By y) = 0 := by
            change e (Ideal.Quotient.mk _ (algebraMap A By y)) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
          rw [h0]; exact Ideal.zero_mem _
        · rw [hz]
          change qy s ∈ Ideal.span {Polynomial.X}
          rw [hX]; exact Ideal.mem_span_singleton_self _
      exact hle hb
    · intro hb
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hb
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e.symm q)
      have h0 : qy (b - r * s) = 0 := by
        rw [map_sub, map_mul, hX]
        have hqyr : qy r = q := by
          change e (Ideal.Quotient.mk _ r) = q
          rw [hr, e.apply_symm_apply]
        rw [hqyr, hq, sub_self]
      have hmem : b - r * s ∈ Ideal.span {algebraMap A By y} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm))
      rw [← add_sub_cancel (r * s) b]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ r (Ideal.subset_span (by simp)))
        (Ideal.span_mono (by simp) hmem)
  rw [hker]
  have _ : (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact Ideal.comap_isMaximal_of_surjective qy (e.surjective.comp Ideal.Quotient.mk_surjective)

/-- Shared chart setup for a 2D regular local ring `(A, 𝔪 = (x, y))` and an `𝔪`-primary ideal
`I'` of order `m`: on `B = A[𝔪/x]`, some power `x^N` lies in `I'_x`, while `I'_x ⊈ (x)`. -/
private lemma weakTransform_pow_and_not_le_span (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A}
    (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    let B := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let I_b := weakTransform x I' m
    (∃ N : ℕ, algebraMap A B x ^ N ∈ I_b) ∧ ¬ I_b ≤ Ideal.span {algebraMap A B x} := by
  intro m B I_b
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hI'0 : I' ≠ ⊥ := ne_bot_of_radical_eq_maximalIdeal hdim hI'
  have hfin_ord : I'.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot I').mp hI'0
  have hm_eq : (m : ℕ∞) = I'.localOrder := ENat.natCast_toNat hfin_ord
  have hI'le : I' ≤ maximalIdeal A ^ m := (Ideal.natCast_le_localOrder_iff I' m).mp hm_eq.le
  have hI'not : ¬ I' ≤ maximalIdeal A ^ (m + 1) := by
    intro h
    have hle := (Ideal.natCast_le_localOrder_iff I' (m + 1)).mpr h
    rw [← hm_eq] at hle
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI'.symm.le
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨N, ?_⟩
    change algebraMap A B x ^ m * algebraMap A B x ^ N ∈ I'.map (algebraMap A B)
    rw [← pow_add, ← map_pow]
    exact Ideal.mem_map_of_mem _ (hN (Ideal.pow_le_pow_right (Nat.le_add_left N m)
      (Ideal.pow_mem_pow hxm (m + N))))
  · intro hle
    apply hI'not
    intro f hf
    have hf_mem : algebraMap A B f ∈ Ideal.span {algebraMap A B x ^ m} * I_b := by
      rw [← map_eq_span_pow_mul_weakTransform hxy hI'le]
      exact Ideal.mem_map_of_mem _ hf
    have hf_pow : algebraMap A B f ∈ Ideal.span {algebraMap A B x ^ (m + 1)} := by
      have h1 := Ideal.mul_mono_right hle hf_mem
      rwa [Ideal.span_singleton_mul_span_singleton, ← pow_succ] at h1
    exact mem_maximalIdeal_pow_of_mem_span_pow_affineBlowup hdim hxy (m + 1) hf_pow

/-- Helper 1a: On the `x`-chart `Bx = A[𝔪/x]`, `Bx / Ix` is spanned over `A` by
`{1, t, …, t^(D-1)}` for some `D : ℕ`. -/
private lemma weakTransform_xChart_span (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A}
    (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Ix := weakTransform x I' m
    let hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let t : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
    ∃ D : ℕ, ∀ z : Bx ⧸ Ix,
      ∃ c : Fin D → A, z = ∑ i : Fin D, c i • Ideal.Quotient.mk Ix (t ^ i.1) := by
  classical
  intro m Bx Ix hym t
  obtain ⟨⟨N, hxN⟩, hIx_not⟩ := weakTransform_pow_and_not_le_span hdim hxy hI'
  have hyt : algebraMap A Bx y = algebraMap A Bx x * t := by
    ext
    change algebraMap A (Localization.Away x) y =
      algebraMap A (Localization.Away x) x * divBy y x
    rw [algebraMap_mul_divBy]
  let ex := affineBlowupQuotSpanEquivPolynomial hdim hxy
  let qx : Bx →+* Polynomial (ResidueField A) :=
    ex.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap A Bx x}))
  have hqx_surj : Function.Surjective qx := ex.surjective.comp Ideal.Quotient.mk_surjective
  have hqx_t : qx t = Polynomial.X := affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hxy
  have hIx_im_ne : Ix.map qx ≠ ⊥ := by
    intro hbot
    apply hIx_not
    intro b hb
    have h0 : qx b = 0 := by
      have hmem : qx b ∈ Ix.map qx := Ideal.mem_map_of_mem qx hb
      rwa [hbot, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp (ex.injective (h0.trans (map_zero ex).symm))
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIx_im_ne
  let q₁ : Polynomial (ResidueField A) := Polynomial.C (q₀.leadingCoeff⁻¹) * q₀
  have hq₁_monic : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀_ne)]
  have hq₁_mem : q₁ ∈ Ix.map qx := Ideal.mul_mem_left _ _ hq₀_mem
  have hqx_const : ∀ r : A, ∃ c : ResidueField A, qx (algebraMap A Bx r) = Polynomial.C c := by
    intro r
    by_cases hrm : r ∈ maximalIdeal A
    · refine ⟨0, ?_⟩
      rw [map_zero]
      have hmem : algebraMap A Bx r ∈ Ideal.span {algebraMap A Bx x} := by
        have hle : (maximalIdeal A).map (algebraMap A Bx) ≤ Ideal.span {algebraMap A Bx x} := by
          rw [← hxy, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨w, hw | hw, rfl⟩
          · rw [hw]; exact Ideal.mem_span_singleton_self _
          · rw [hw, hyt]; exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
        exact hle (Ideal.mem_map_of_mem _ hrm)
      change ex (Ideal.Quotient.mk _ (algebraMap A Bx r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    · have hu : IsUnit (qx (algebraMap A Bx r)) :=
        ((notMem_maximalIdeal.mp hrm).map (algebraMap A Bx)).map qx
      obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hu
      exact ⟨c, hc.symm⟩
  choose φ hφ using hqx_const
  have hqx_aeval_eq : ∀ p : A[X],
      qx (Polynomial.aeval t p) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i := by
    intro p
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow, hφ, hqx_t]
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨b, hb⟩ := hqx_surj (Polynomial.C c)
    obtain ⟨p, rfl⟩ := aeval_divBy_surj hxy b
    refine ⟨p.coeff 0, ?_⟩
    have h0 : (qx (Polynomial.aeval t p)).coeff 0 = c := by rw [hb, coeff_C_zero]
    rw [hqx_aeval_eq p] at h0
    have hsc : (∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i).coeff 0 =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          (Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i).coeff 0 :=
      map_sum (Polynomial.lcoeff (ResidueField A) 0) _ _
    rw [hsc] at h0
    have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (φ (p.coeff i)) * Polynomial.X ^ i).coeff 0 =
          if i = 0 then φ (p.coeff 0) else 0 := fun i _ ↦ by
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hi : i = 0
      · subst hi; simp
      · have hi' : 0 ≠ i := Ne.symm hi; simp [hi, hi']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    simpa using h0
  let d₁ := q₁.natDegree
  choose a ha using fun i : ℕ ↦ hφ_surj (q₁.coeff i)
  let p₁ : A[X] :=
    Polynomial.X ^ d₁ + ∑ i ∈ Finset.range d₁, Polynomial.C (a i) * Polynomial.X ^ i
  have hp₁_monic : p₁.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d₁)).mpr fun i hi ↦ ?_
    calc (Polynomial.C (a i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (a i)).degree + (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ = (i : WithBot ℕ) := zero_add _
      _ < (d₁ : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
  have hqx_aeval : qx (Polynomial.aeval t p₁) = q₁ := by
    have h1 : qx (Polynomial.aeval t p₁) =
        Polynomial.X ^ d₁ +
          ∑ i ∈ Finset.range d₁, Polynomial.C (q₁.coeff i) * Polynomial.X ^ i := by
      dsimp only [p₁]
      rw [map_add (Polynomial.aeval t), map_add qx, map_pow (Polynomial.aeval t),
        Polynomial.aeval_X, map_pow qx, hqx_t, map_sum (Polynomial.aeval t), map_sum qx]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul (Polynomial.aeval t), Polynomial.aeval_C, map_pow (Polynomial.aeval t),
        Polynomial.aeval_X, map_mul qx, map_pow qx, hφ (a i), hqx_t, ha i]
    rw [h1]
    ext k
    have hsc : (∑ i ∈ Finset.range d₁, Polynomial.C (q₁.coeff i) * Polynomial.X ^ i).coeff k =
        ∑ i ∈ Finset.range d₁, (Polynomial.C (q₁.coeff i) * Polynomial.X ^ i).coeff k :=
      map_sum (Polynomial.lcoeff (ResidueField A) k) _ _
    rw [coeff_add, coeff_X_pow, hsc]
    have hsum_k : ∑ i ∈ Finset.range d₁, (Polynomial.C (q₁.coeff i) * Polynomial.X ^ i).coeff k =
        if k < d₁ then q₁.coeff k else 0 := by
      have h2 : ∀ i ∈ Finset.range d₁,
          (Polynomial.C (q₁.coeff i) * Polynomial.X ^ i).coeff k =
            if i = k then q₁.coeff k else 0 := fun i _ ↦ by
        rw [coeff_C_mul, coeff_X_pow]
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik; simp [hik, hki]
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
      simp only [Finset.mem_range]
    rw [hsum_k]
    by_cases hk : k < d₁
    · have hne : k ≠ d₁ := ne_of_lt hk; simp [hk, hne]
    · by_cases hkd : k = d₁
      · subst hkd
        have hlc : q₁.coeff d₁ = 1 := hq₁_monic.coeff_natDegree
        simp [hlc]
      · have hgt : d₁ < k := by omega
        simp [hk, hkd, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  obtain ⟨b₀, hb₀Ix, hqxb₀⟩ :=
    (Ideal.mem_map_iff_of_surjective qx hqx_surj).mp (hqx_aeval ▸ hq₁_mem)
  have hp₁_mem : Polynomial.aeval t p₁ ∈ Ix ⊔ Ideal.span {algebraMap A Bx x} := by
    have h0 : qx (Polynomial.aeval t p₁ - b₀) = 0 := by rw [map_sub, hqxb₀, sub_self]
    have hdiff : Polynomial.aeval t p₁ - b₀ ∈ Ideal.span {algebraMap A Bx x} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (ex.injective (h0.trans (map_zero ex).symm))
    have heq : Polynomial.aeval t p₁ = b₀ + (Polynomial.aeval t p₁ - b₀) :=
      (add_sub_cancel b₀ _).symm
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hb₀Ix) (Ideal.mem_sup_right hdiff)
  have hp₁N_mem : Polynomial.aeval t (p₁ ^ N) ∈ Ix := by
    rw [map_pow]
    obtain ⟨b, hbIx, c, hc, hbc⟩ := Submodule.mem_sup.mp hp₁_mem
    have hsub : Polynomial.aeval t p₁ - b = c := sub_eq_iff_eq_add'.mpr hbc.symm
    have hpow : (Polynomial.aeval t p₁ - b) ^ N ∈ Ix := by
      rw [hsub]
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      rw [mul_pow]
      exact Ideal.mul_mem_left _ _ hxN
    exact pow_mem_of_sub_pow_mem hbIx hpow
  let D : ℕ := (p₁ ^ N).natDegree + 1
  refine ⟨D, fun z ↦ ?_⟩
  induction z using Submodule.Quotient.induction_on with | _ b =>
    obtain ⟨f, rfl⟩ := aeval_divBy_surj hxy b
    let rem := f %ₘ (p₁ ^ N)
    have hmon : (p₁ ^ N).Monic := hp₁_monic.pow N
    have hdiv := Polynomial.modByMonic_add_div f (p₁ ^ N)
    have hdeg : rem.natDegree < D := by
      by_cases h0 : rem = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_lt_succ _
      · have hlt : rem.degree < (p₁ ^ N).degree := Polynomial.degree_modByMonic_lt f hmon
        have h1 : (rem.natDegree : WithBot ℕ) < ((p₁ ^ N).natDegree : WithBot ℕ) := by
          rwa [← Polynomial.degree_eq_natDegree h0, ← Polynomial.degree_eq_natDegree hmon.ne_zero]
        exact Nat.lt_succ_of_lt (WithBot.coe_lt_coe.mp h1)
    refine ⟨fun i ↦ rem.coeff i.1, ?_⟩
    have hrem_eq : Ideal.Quotient.mk Ix (Polynomial.aeval t f) =
        Ideal.Quotient.mk Ix (Polynomial.aeval t rem) := by
      rw [Ideal.Quotient.eq, ← hdiv]
      have hsub : rem + p₁ ^ N * (f /ₘ p₁ ^ N) - rem = p₁ ^ N * (f /ₘ p₁ ^ N) := by
        rw [add_sub_cancel_left]
      rw [← map_sub, hsub, map_mul]
      exact Ideal.mul_mem_right _ Ix hp₁N_mem
    have haeval_rem : Polynomial.aeval t rem =
        ∑ i ∈ Finset.range D,
          Polynomial.aeval t (Polynomial.monomial i (rem.coeff i)) := by
      conv_lhs => rw [rem.as_sum_range' D hdeg]
      exact map_sum (Polynomial.aeval (R := A) t) _ _
    change Ideal.Quotient.mk Ix (Polynomial.aeval t f) = _
    rw [hrem_eq, haeval_rem, map_sum, ← Fin.sum_univ_eq_sum_range _ D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def, (Ideal.Quotient.mk Ix).map_mul]
    rfl

/-- Helper 1b: Every prime of `Bx` containing `Ix` is maximal, and `V(Ix)` is finite. -/
private lemma weakTransform_xChart_finite (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A}
    (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Ix := weakTransform x I' m
    (∀ P : PrimeSpectrum Bx, Ix ≤ P.asIdeal → P.asIdeal.IsMaximal) ∧
      {P : PrimeSpectrum Bx | Ix ≤ P.asIdeal}.Finite := by
  classical
  intro m Bx Ix
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  let t : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  have _ : IsNoetherianRing Bx :=
    isNoetherianRing_of_surjective A[X] Bx (Polynomial.aeval t).toRingHom (aeval_divBy_surj hxy)
  obtain ⟨⟨N, hxN⟩, hIx_not⟩ := weakTransform_pow_and_not_le_span hdim hxy hI'
  let ex := affineBlowupQuotSpanEquivPolynomial hdim hxy
  let qx : Bx →+* Polynomial (ResidueField A) :=
    ex.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap A Bx x}))
  have hqx_surj : Function.Surjective qx := ex.surjective.comp Ideal.Quotient.mk_surjective
  have hIx_im_ne : Ix.map qx ≠ ⊥ := by
    intro hbot
    apply hIx_not
    intro b hb
    have h0 : qx b = 0 := by
      have hmem : qx b ∈ Ix.map qx := Ideal.mem_map_of_mem qx hb
      rwa [hbot, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp (ex.injective (h0.trans (map_zero ex).symm))
  have hP_max : ∀ P : PrimeSpectrum Bx, Ix ≤ P.asIdeal → P.asIdeal.IsMaximal := by
    intro P hP
    have hxP : algebraMap A Bx x ∈ P.asIdeal := P.isPrime.mem_of_pow_mem N (hP hxN)
    have hker_le : RingHom.ker qx ≤ P.asIdeal := by
      intro b hb
      have hmem : b ∈ Ideal.span {algebraMap A Bx x} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (ex.injective (hb.trans (map_zero ex).symm))
      exact (Ideal.span_singleton_le_iff_mem P.asIdeal).mpr hxP hmem
    let Qp : Ideal (Polynomial (ResidueField A)) := P.asIdeal.map qx
    have hQp_prime : Qp.IsPrime := Ideal.map_isPrime_of_surjective hqx_surj hker_le
    have hQp_ne : Qp ≠ ⊥ := fun hbot ↦
      hIx_im_ne (le_bot_iff.mp (hbot ▸ Ideal.map_mono hP))
    have _ : Qp.IsMaximal := hQp_prime.isMaximal hQp_ne
    have hcomap_eq : Qp.comap qx = P.asIdeal := by
      ext b
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective qx hqx_surj]
      constructor
      · rintro ⟨a, ha, hab⟩
        have hdiff : b - a ∈ RingHom.ker qx := by
          rw [RingHom.mem_ker, map_sub, hab, sub_self]
        rw [← add_sub_cancel a b]
        exact P.asIdeal.add_mem ha (hker_le hdiff)
      · intro hb; exact ⟨b, hb, rfl⟩
    rw [← hcomap_eq]
    exact Ideal.comap_isMaximal_of_surjective qx hqx_surj
  refine ⟨hP_max, ?_⟩
  have hmin_fin : (minimalPrimes (Bx ⧸ Ix)).Finite :=
    minimalPrimes.finite_of_isNoetherianRing (Bx ⧸ Ix)
  have himg := hmin_fin.image (fun Q : Ideal (Bx ⧸ Ix) ↦ Q.comap (Ideal.Quotient.mk Ix))
  refine (himg.preimage (f := PrimeSpectrum.asIdeal)
    (fun P _ Q _ hPQ ↦ PrimeSpectrum.ext hPQ)).subset ?_
  intro P hP
  have hPmax : P.asIdeal.IsMaximal := hP_max P hP
  let Q : Ideal (Bx ⧸ Ix) := P.asIdeal.map (Ideal.Quotient.mk Ix)
  have hQ_prime : Q.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hP)
  have hQ_min : Q ∈ minimalPrimes (Bx ⧸ Ix) := by
    refine ⟨⟨hQ_prime, bot_le⟩, fun R ⟨hR_prime, _⟩ hRQ ↦ ?_⟩
    have hR_le : R.comap (Ideal.Quotient.mk Ix) ≤ P.asIdeal := by
      intro b hb
      have hmem : Ideal.Quotient.mk Ix b ∈ Q := hRQ hb
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
      obtain ⟨a, ha, hab⟩ := hmem
      have hdiff : b - a ∈ Ix := Ideal.Quotient.eq.mp hab.symm
      rw [← add_sub_cancel a b]; exact P.asIdeal.add_mem ha (hP hdiff)
    have hR_max : (R.comap (Ideal.Quotient.mk Ix)).IsMaximal :=
      hP_max ⟨R.comap (Ideal.Quotient.mk Ix), Ideal.comap_isPrime _ _⟩ (by
        intro b hb
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hb]
        exact R.zero_mem)
    have heq : R.comap (Ideal.Quotient.mk Ix) = P.asIdeal :=
      hR_max.eq_of_le hPmax.ne_top hR_le
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hbP : b ∈ P.asIdeal := by
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
      obtain ⟨a, ha, hab⟩ := hz
      have hdiff : b - a ∈ Ix := Ideal.Quotient.eq.mp hab.symm
      rw [← add_sub_cancel a b]; exact P.asIdeal.add_mem ha (hP hdiff)
    rw [← heq] at hbP
    exact hbP
  refine ⟨Q, hQ_min, ?_⟩
  ext b
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨a, ha, hab⟩
    have hdiff : b - a ∈ Ix := Ideal.Quotient.eq.mp hab.symm
    rw [← add_sub_cancel a b]; exact P.asIdeal.add_mem ha (hP hdiff)
  · intro hb; exact ⟨b, hb, rfl⟩

omit [IsRegularLocalRing A] in
/-- Helper 1c: General CRT length inequality for an ideal `I` in a Noetherian `A`-algebra `R`
whose vanishing locus `V(I)` is finite and consists exclusively of maximal ideals. -/
private lemma sum_localQuotientLength_le {R : Type u} [CommRing R] [Algebra A R]
    [IsNoetherianRing R] (I : Ideal R)
    (hP_max : ∀ P : PrimeSpectrum R, I ≤ P.asIdeal → P.asIdeal.IsMaximal)
    (hfin : {P : PrimeSpectrum R | I ≤ P.asIdeal}.Finite) :
    (∑ P ∈ hfin.toFinset, localQuotientLength I P.asIdeal) ≤ Module.length A (R ⧸ I) := by
  classical
  have hP_pow : ∀ P ∈ hfin.toFinset, ∃ e : ℕ,
      (P.asIdeal.map (algebraMap R (Localization.AtPrime P.asIdeal))) ^ e ≤
        I.map (algebraMap R (Localization.AtPrime P.asIdeal)) := by
    intro P hP
    have hIP : I ≤ P.asIdeal := hfin.mem_toFinset.mp hP
    have hrad : P.asIdeal.map (algebraMap R (Localization.AtPrime P.asIdeal)) ≤
        (I.map (algebraMap R (Localization.AtPrime P.asIdeal))).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun Q ⟨hQ_le, hQ_prime⟩ ↦ ?_
      have hQ_under : I ≤ Q.comap (algebraMap R (Localization.AtPrime P.asIdeal)) :=
        fun b hb ↦ hQ_le (Ideal.mem_map_of_mem _ hb)
      have hQ_le_P : Q.comap (algebraMap R (Localization.AtPrime P.asIdeal)) ≤ P.asIdeal := by
        intro b hb
        by_contra hbP
        have hu : IsUnit (algebraMap R (Localization.AtPrime P.asIdeal) b) :=
          IsLocalization.map_units (Localization.AtPrime P.asIdeal)
            (⟨b, hbP⟩ : P.asIdeal.primeCompl)
        exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q hb hu)
      have hQ_max : (Q.comap (algebraMap R (Localization.AtPrime P.asIdeal))).IsMaximal :=
        hP_max ⟨_, Ideal.comap_isPrime _ _⟩ hQ_under
      have heq : Q.comap (algebraMap R (Localization.AtPrime P.asIdeal)) = P.asIdeal :=
        hQ_max.eq_of_le (hP_max P hIP).ne_top hQ_le_P
      exact Ideal.map_le_iff_le_comap.mpr heq.ge
    exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  let S := hfin.toFinset
  let F (P : S) :=
    Localization.AtPrime P.1.asIdeal ⧸ I.map (algebraMap R (Localization.AtPrime P.1.asIdeal))
  let f_comp (P : S) : R →+* F P :=
    (Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime P.1.asIdeal))
  let K (P : S) : Ideal R := RingHom.ker (f_comp P)
  have hK_pow : ∀ P : S, ∃ e : ℕ, P.1.asIdeal ^ e ≤ K P := fun P ↦ by
    obtain ⟨e, he⟩ := hP_pow P.1 P.2
    refine ⟨e, fun b hb ↦ ?_⟩
    change Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime P.1.asIdeal) b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact he (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hb)
  have hI_le_K : ∀ P : S, I ≤ K P := fun P b hb ↦ by
    change Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime P.1.asIdeal) b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hb
  have hcoprime : Pairwise fun P Q : S ↦ IsCoprime (K P) (K Q) := by
    intro P Q hPQ
    obtain ⟨eP, heP⟩ := hK_pow P
    obtain ⟨eQ, heQ⟩ := hK_pow Q
    have hPmax : P.1.asIdeal.IsMaximal := hP_max P.1 (hfin.mem_toFinset.mp P.2)
    have hQmax : Q.1.asIdeal.IsMaximal := hP_max Q.1 (hfin.mem_toFinset.mp Q.2)
    have hne : P.1.asIdeal ≠ Q.1.asIdeal := fun h ↦ hPQ (Subtype.ext (PrimeSpectrum.ext h))
    have hcop0 : IsCoprime P.1.asIdeal Q.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (hPmax.coprime_of_ne hQmax hne)
    have hcop1 : IsCoprime (P.1.asIdeal ^ eP) (Q.1.asIdeal ^ eQ) := hcop0.pow
    rw [Ideal.isCoprime_iff_sup_eq] at hcop1 ⊢
    exact top_unique (hcop1 ▸ sup_le_sup heP heQ)
  let ψRing : (R ⧸ I) →+* (∀ P : S, F P) :=
    Ideal.Quotient.lift I (RingHom.pi f_comp) fun b hb ↦ by
      ext P; exact hI_le_K P hb
  let ψ : (R ⧸ I) →ₗ[A] (∀ P : S, F P) :=
    { toFun := ψRing
      map_add' := ψRing.map_add
      map_smul' := fun a z ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, ψRing.map_mul]
        ext P
        change ψRing (Ideal.Quotient.mk I (algebraMap A R a)) P * ψRing z P = a • ψRing z P
        rw [Ideal.Quotient.lift_mk, RingHom.pi_apply, Algebra.smul_def]
        rfl }
  have hψ_surj : Function.Surjective ψ := by
    intro g
    have hsurj_each : ∀ P : S, Function.Surjective (f_comp P) := fun P ↦ by
      obtain ⟨e, he⟩ := hP_pow P.1 P.2
      have _ : P.1.asIdeal.IsMaximal := hP_max P.1 (hfin.mem_toFinset.mp P.2)
      exact surjective_mk_comp_algebraMap_atPrime_of_pow_le P.1.asIdeal he
    choose b hb using fun P : S ↦ hsurj_each P (g P)
    let crt := Ideal.quotientInfRingEquivPiQuotient K hcoprime
    obtain ⟨z, hz⟩ := crt.surjective (fun P ↦ Ideal.Quotient.mk (K P) (b P))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk I r, ?_⟩
    ext P
    have hP_eq : Ideal.Quotient.mk (K P) r = Ideal.Quotient.mk (K P) (b P) := by
      have := congrFun hz P
      rwa [Ideal.quotientInfRingEquivPiQuotient_mk_apply] at this
    have hdiff : r - b P ∈ K P := Ideal.Quotient.eq.mp hP_eq
    change f_comp P r = g P
    rw [← hb P]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hdiff)
  have hlen_pi : Module.length A (∀ P : S, F P) ≤ Module.length A (R ⧸ I) := by
    rw [← (LinearMap.quotKerEquivOfSurjective ψ hψ_surj).length_eq]
    exact (TauCeti.length_quotient_anti (bot_le : (⊥ : Submodule A (R ⧸ I)) ≤ LinearMap.ker ψ))
      |>.trans_eq (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq
  calc ∑ P ∈ S, localQuotientLength I P.asIdeal
      = ∑ P : S, Module.length (Localization.AtPrime P.1.asIdeal) (F P) :=
          (Finset.sum_attach S _).symm
    _ ≤ ∑ P : S, Module.length A (F P) := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          exact length_restrictScalars_le A (Localization.AtPrime P.1.asIdeal) (F P)
    _ = Module.length A (∀ P : S, F P) := (Module.length_pi_of_fintype (R := A) F).symm
    _ ≤ Module.length A (R ⧸ I) := hlen_pi

/-- Helper 2a: On the `y`-chart `By = A[𝔪/y]`, there exist `e₀, N : ℕ` and `G ∉ infinityIdeal hxy`
such that `y^N ∈ Iy` and `s^(e₀*N) * G^N ∈ Iy`. -/
private lemma weakTransform_yChart_witness (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A}
    (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
    let Iy := weakTransform y I' m
    let hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
    let s : By := ⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩
    ∃ (e₀ N : ℕ) (G : By),
      G ∉ infinityIdeal hxy ∧ algebraMap A By y ^ N ∈ Iy ∧ s ^ (e₀ * N) * G ^ N ∈ Iy := by
  classical
  intro m By Iy hxm s
  have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  obtain ⟨⟨N, hyN⟩, hIy_not⟩ := weakTransform_pow_and_not_le_span hdim hyx hI'
  let ey := affineBlowupQuotSpanEquivPolynomial hdim hyx
  let qy : By →+* Polynomial (ResidueField A) :=
    ey.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap A By y}))
  have hqy_surj : Function.Surjective qy := ey.surjective.comp Ideal.Quotient.mk_surjective
  have hqy_s : qy s = Polynomial.X := affineBlowupQuotSpanEquivPolynomial_mk_divBy hdim hyx
  have hIy_im_ne : Iy.map qy ≠ ⊥ := by
    intro hbot
    apply hIy_not
    intro b hb
    have h0 : qy b = 0 := by
      have hmem : qy b ∈ Iy.map qy := Ideal.mem_map_of_mem qy hb
      rwa [hbot, Ideal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp (ey.injective (h0.trans (map_zero ey).symm))
  obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIy_im_ne
  let e₀ := r₀.rootMultiplicity 0
  have hdvd : Polynomial.X ^ e₀ ∣ r₀ := by
    simpa only [map_zero, sub_zero] using Polynomial.pow_rootMultiplicity_dvd r₀ 0
  obtain ⟨g₀, hr₀_eq⟩ := hdvd
  have hg₀0 : g₀.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨h', rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    have hdvd_succ : (Polynomial.X - Polynomial.C 0) ^ (e₀ + 1) ∣ r₀ :=
      ⟨h', by rw [hr₀_eq, map_zero, sub_zero, pow_succ]; ring⟩
    have hle : e₀ + 1 ≤ e₀ := (Polynomial.le_rootMultiplicity_iff hr₀_ne).mpr hdvd_succ
    omega
  obtain ⟨G, hG⟩ := hqy_surj g₀
  have hG_not_Minf : G ∉ infinityIdeal hxy := by
    intro hGM
    have hqy_Minf : qy G ∈ Ideal.span {Polynomial.X} := by
      have hle : infinityIdeal hxy ≤
          (Ideal.span {Polynomial.X} : Ideal (Polynomial (ResidueField A))).comap qy := by
        change Ideal.span {algebraMap A By y, s} ≤ _
        rw [Ideal.span_le]
        rintro z (hz | hz)
        · rw [SetLike.mem_coe, Ideal.mem_comap, hz]
          have h0 : qy (algebraMap A By y) = 0 := by
            change ey (Ideal.Quotient.mk _ (algebraMap A By y)) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
          rw [h0]; exact Ideal.zero_mem _
        · rw [SetLike.mem_coe, Ideal.mem_comap, hz, hqy_s]
          exact Ideal.mem_span_singleton_self _
      exact hle hGM
    rw [hG] at hqy_Minf
    exact hg₀0 (Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hqy_Minf))
  have hsG_mem : s ^ e₀ * G ∈ Iy ⊔ Ideal.span {algebraMap A By y} := by
    obtain ⟨b, hbIy, hqyb⟩ := (Ideal.mem_map_iff_of_surjective qy hqy_surj).mp hr₀_mem
    have hdiff : s ^ e₀ * G - b ∈ Ideal.span {algebraMap A By y} := by
      have h0 : qy (s ^ e₀ * G - b) = 0 := by
        rw [map_sub, map_mul, map_pow, hqy_s, hG, ← hr₀_eq, hqyb, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (ey.injective (h0.trans (map_zero ey).symm))
    rw [← add_sub_cancel b (s ^ e₀ * G)]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hbIy) (Ideal.mem_sup_right hdiff)
  have hsGN_mem : s ^ (e₀ * N) * G ^ N ∈ Iy := by
    rw [pow_mul, ← mul_pow]
    obtain ⟨b, hbIy, c, hc, hbc⟩ := Submodule.mem_sup.mp hsG_mem
    have hsub : s ^ e₀ * G - b = c := sub_eq_iff_eq_add'.mpr hbc.symm
    have hpow : (s ^ e₀ * G - b) ^ N ∈ Iy := by
      rw [hsub]
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      rw [mul_pow]
      exact Ideal.mul_mem_left _ _ hyN
    exact pow_mem_of_sub_pow_mem hbIy hpow
  exact ⟨e₀, N, G, hG_not_Minf, hyN, hsGN_mem⟩

omit [IsRegularLocalRing A] in
/-- Helper 2b (generic over any `A`-algebra `By`): given `M_inf = (y, s)` maximal, `G ∉ M_inf`,
`y^N ∈ Iy`, `s^(e₀*N) * G^N ∈ Iy`, and `By = A[s]`, `s^E ∈ Iy_inf` and `By_inf / Iy_inf` is
spanned over `A` by `{1, s, …, s^(E-1)}`. -/
private lemma infinity_span_of_witness {By : Type u} [CommRing By] [Algebra A By]
    {M_inf Iy : Ideal By} [M_inf.IsMaximal] {y s G : By} {e₀ N : ℕ}
    (hP : M_inf = Ideal.span {y, s}) (hG : G ∉ M_inf)
    (hyN : y ^ N ∈ Iy) (hsGN : s ^ (e₀ * N) * G ^ N ∈ Iy)
    (hsurj : Function.Surjective (Polynomial.aeval (R := A) s)) :
    let E := e₀ * N + N + 1
    let By_inf := Localization.AtPrime M_inf
    let Iy_inf := Iy.map (algebraMap By By_inf)
    algebraMap By By_inf s ^ E ∈ Iy_inf ∧
      (∀ z : By_inf ⧸ Iy_inf,
        ∃ c : Fin E → A,
          z = ∑ i : Fin E, c i • Ideal.Quotient.mk Iy_inf (algebraMap By By_inf (s ^ i.1))) := by
  intro E By_inf Iy_inf
  let loc : By →+* By_inf := algebraMap By By_inf
  have hGN_unit : IsUnit (loc (G ^ N)) :=
    IsLocalization.map_units By_inf (⟨G ^ N, M_inf.primeCompl.pow_mem hG N⟩ : M_inf.primeCompl)
  have hmem_loc : loc s ^ (e₀ * N) * loc (G ^ N) ∈ Iy_inf := by
    rw [← loc.map_pow, ← loc.map_mul]; exact Ideal.mem_map_of_mem loc hsGN
  obtain ⟨u, hu⟩ := hGN_unit
  rw [← hu] at hmem_loc
  have hse0N : loc s ^ (e₀ * N) ∈ Iy_inf := by
    have h1 := Iy_inf.mul_mem_right (u⁻¹ : By_infˣ).val hmem_loc
    rwa [mul_assoc, Units.mul_inv, mul_one] at h1
  have hsE : loc s ^ E ∈ Iy_inf := by
    have hpow_eq : E = e₀ * N + (N + 1) := by dsimp [E]; omega
    rw [hpow_eq, pow_add]
    exact Iy_inf.mul_mem_right _ hse0N
  have hMinf_pow : (M_inf.map loc) ^ (E + N) ≤ Iy_inf := by
    have hgen : M_inf.map loc = Ideal.span {loc y, loc s} := by
      rw [← Set.image_pair (f := loc), ← Ideal.map_span, ← hP]
    rw [hgen]
    intro z hz
    obtain ⟨c, rfl⟩ := exists_homog_sum_eq_of_mem_span_pair_pow (E + N) hz
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    by_cases hi : E ≤ i.1
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, pow_add, ← mul_assoc]
      exact Iy_inf.mul_mem_right _ (Iy_inf.mul_mem_left _ hsE)
    · have hle : N ≤ E + N - i.1 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      rw [hj, pow_add]
      have hyN_loc : loc y ^ N ∈ Iy_inf := by
        rw [← loc.map_pow]; exact Ideal.mem_map_of_mem loc hyN
      have hterm : c i * (loc y ^ N * loc y ^ j) * loc s ^ i.1 =
          (c i * loc y ^ j * loc s ^ i.1) * loc y ^ N := by ring
      rw [hterm]
      exact Iy_inf.mul_mem_left _ hyN_loc
  refine ⟨hsE, fun z ↦ ?_⟩
  obtain ⟨b, rfl⟩ := surjective_mk_comp_algebraMap_atPrime_of_pow_le M_inf hMinf_pow z
  obtain ⟨f, rfl⟩ := hsurj b
  refine ⟨fun i ↦ f.coeff i.1, ?_⟩
  let q_inf : By →+* By_inf ⧸ Iy_inf := (Ideal.Quotient.mk Iy_inf).comp loc
  change q_inf (Polynomial.aeval s f) = _
  have haeval_f : Polynomial.aeval s f =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        Polynomial.aeval s (Polynomial.C (f.coeff i) * Polynomial.X ^ i) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    exact map_sum (Polynomial.aeval (R := A) s) _ _
  rw [haeval_f, map_sum q_inf]
  have hsplit : ∑ i ∈ Finset.range (f.natDegree + 1),
        q_inf (Polynomial.aeval s (Polynomial.C (f.coeff i) * Polynomial.X ^ i)) =
      ∑ i ∈ Finset.range E,
        q_inf (Polynomial.aeval s (Polynomial.C (f.coeff i) * Polynomial.X ^ i)) := by
    refine Finset.sum_congr_of_eq_on_inter
      (fun i _ hnot ↦ ?_) (fun i _ hnot ↦ ?_) (fun _ _ _ ↦ rfl)
    · have hge : E ≤ i := not_lt.mp (Finset.mem_range.not.mp hnot)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, q_inf.map_mul, q_inf.map_pow]
      change Ideal.Quotient.mk Iy_inf (loc (algebraMap A By (f.coeff (E + j)))) *
        Ideal.Quotient.mk Iy_inf (loc s) ^ (E + j) = 0
      rw [← (Ideal.Quotient.mk Iy_inf).map_pow, ← (Ideal.Quotient.mk Iy_inf).map_mul,
        Ideal.Quotient.eq_zero_iff_mem, pow_add]
      exact Iy_inf.mul_mem_left _ (Iy_inf.mul_mem_right _ hsE)
    · have hgt : f.natDegree < i := by
        have := not_lt.mp (Finset.mem_range.not.mp hnot); omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, map_zero,
        q_inf.map_zero]
  rw [hsplit, ← Fin.sum_univ_eq_sum_range _ E]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, q_inf.map_mul, Algebra.smul_def]
  rfl

/-- Helper 3 (generic over any two chart `A`-algebras `Bx, By`): constructs the surjective
`A`-linear map `Φ : 𝔪^(m+k) / I' 𝔪^k ↠ (Bx / Ix) × (By_inf / Iy_inf)` for `k = D + E`,
and concludes the strict Zariski colength drop. -/
private lemma blowup_length_drop_of_charts {Bx By : Type u} [CommRing Bx] [CommRing By]
    [Algebra A Bx] [Algebra A By] [IsDomain Bx] [IsDomain By]
    {x y : A} (hxy : Ideal.span {x, y} = maximalIdeal A)
    {I' : Ideal A} {m : ℕ}
    {t : Bx} {s : By} {Ix : Ideal Bx} {Iy M_inf : Ideal By} [M_inf.IsPrime]
    (hrx0 : algebraMap A Bx x ≠ 0) (hry0 : algebraMap A By y ≠ 0)
    (hyt : algebraMap A Bx y = algebraMap A Bx x * t)
    (hxs : algebraMap A By x = algebraMap A By y * s)
    (hmap_x : I'.map (algebraMap A Bx) = Ideal.span {algebraMap A Bx x ^ m} * Ix)
    (hmap_y : I'.map (algebraMap A By) = Ideal.span {algebraMap A By y ^ m} * Iy)
    {D E : ℕ}
    (hBx_span : ∀ z : Bx ⧸ Ix,
      ∃ c : Fin D → A, z = ∑ i : Fin D, c i • Ideal.Quotient.mk Ix (t ^ i.1))
    (hsE_inf : algebraMap By (Localization.AtPrime M_inf) s ^ E ∈
      Iy.map (algebraMap By (Localization.AtPrime M_inf)))
    (hBy_inf_span : ∀ z : Localization.AtPrime M_inf ⧸
        Iy.map (algebraMap By (Localization.AtPrime M_inf)),
      ∃ c : Fin E → A,
        z = ∑ i : Fin E, c i • Ideal.Quotient.mk _
          (algebraMap By (Localization.AtPrime M_inf) (s ^ i.1))) :
    Module.length A (Bx ⧸ Ix) + localQuotientLength Iy M_inf ≤
      Module.length A (↥(maximalIdeal A ^ (m + (D + E))) ⧸
        Submodule.comap (maximalIdeal A ^ (m + (D + E))).subtype
          (I' * maximalIdeal A ^ (D + E))) := by
  classical
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let By_inf := Localization.AtPrime M_inf
  let Iy_inf : Ideal By_inf := Iy.map (algebraMap By By_inf)
  let k : ℕ := D + E
  have hdiv_x : ∀ a ∈ maximalIdeal A ^ (m + k),
      ∃ b : Bx, algebraMap A Bx x ^ (m + k) * b = algebraMap A Bx a := by
    intro a ha
    have hle : (maximalIdeal A ^ (m + k)).map (algebraMap A Bx) ≤
        Ideal.span {algebraMap A Bx x ^ (m + k)} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
      refine ideal_pow_mono ?_ (m + k)
      rw [← hxy, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨w, hw | hw, rfl⟩
      · rw [hw]; exact Ideal.mem_span_singleton_self _
      · rw [hw, hyt]; exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_map_of_mem _ ha))
    exact ⟨b, by rw [mul_comm, hb]⟩
  have hdiv_y : ∀ a ∈ maximalIdeal A ^ (m + k),
      ∃ b : By, algebraMap A By y ^ (m + k) * b = algebraMap A By a := by
    intro a ha
    have hle : (maximalIdeal A ^ (m + k)).map (algebraMap A By) ≤
        Ideal.span {algebraMap A By y ^ (m + k)} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
      refine ideal_pow_mono ?_ (m + k)
      rw [← hyx, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨w, hw | hw, rfl⟩
      · rw [hw]; exact Ideal.mem_span_singleton_self _
      · rw [hw, hxs]; exact Ideal.mul_mem_right s _ (Ideal.mem_span_singleton_self _)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_map_of_mem _ ha))
    exact ⟨b, by rw [mul_comm, hb]⟩
  choose gx hgx using fun a : ↥(maximalIdeal A ^ (m + k)) ↦ hdiv_x a.1 a.2
  choose gy hgy using fun a : ↥(maximalIdeal A ^ (m + k)) ↦ hdiv_y a.1 a.2
  have hgx_eq : ∀ (a : ↥(maximalIdeal A ^ (m + k))) (b : Bx),
      algebraMap A Bx x ^ (m + k) * b = algebraMap A Bx a.1 → gx a = b := fun a b hb ↦
    mul_left_cancel₀ (pow_ne_zero (m + k) hrx0) ((hgx a).trans hb.symm)
  have hgy_eq : ∀ (a : ↥(maximalIdeal A ^ (m + k))) (b : By),
      algebraMap A By y ^ (m + k) * b = algebraMap A By a.1 → gy a = b := fun a b hb ↦
    mul_left_cancel₀ (pow_ne_zero (m + k) hry0) ((hgy a).trans hb.symm)
  let mkIx : Bx →+* Bx ⧸ Ix := Ideal.Quotient.mk Ix
  let mkIy : By →+* By_inf ⧸ Iy_inf := (Ideal.Quotient.mk Iy_inf).comp (algebraMap By By_inf)
  let Φ : ↥(maximalIdeal A ^ (m + k)) →ₗ[A] ((Bx ⧸ Ix) × (By_inf ⧸ Iy_inf)) :=
    { toFun := fun a ↦ (mkIx (gx a), mkIy (gy a))
      map_add' := fun a₁ a₂ ↦ by
        have h1 : gx (a₁ + a₂) = gx a₁ + gx a₂ := hgx_eq (a₁ + a₂) (gx a₁ + gx a₂)
          (by rw [mul_add, hgx a₁, hgx a₂, ← (algebraMap A Bx).map_add]; rfl)
        have h2 : gy (a₁ + a₂) = gy a₁ + gy a₂ := hgy_eq (a₁ + a₂) (gy a₁ + gy a₂)
          (by rw [mul_add, hgy a₁, hgy a₂, ← (algebraMap A By).map_add]; rfl)
        exact Prod.ext
          (by change mkIx (gx (a₁ + a₂)) = mkIx (gx a₁) + mkIx (gx a₂); rw [h1, mkIx.map_add])
          (by change mkIy (gy (a₁ + a₂)) = mkIy (gy a₁) + mkIy (gy a₂); rw [h2, mkIy.map_add])
      map_smul' := fun r a ↦ by
        have h1 : gx (r • a) = algebraMap A Bx r * gx a := hgx_eq (r • a) _
          (by rw [mul_left_comm, hgx a, ← (algebraMap A Bx).map_mul]; rfl)
        have h2 : gy (r • a) = algebraMap A By r * gy a := hgy_eq (r • a) _
          (by rw [mul_left_comm, hgy a, ← (algebraMap A By).map_mul]; rfl)
        exact Prod.ext
          (by change mkIx (gx (r • a)) = r • mkIx (gx a)
              rw [h1, mkIx.map_mul, Algebra.smul_def]; rfl)
          (by change mkIy (gy (r • a)) = r • mkIy (gy a)
              rw [h2, mkIy.map_mul, Algebra.smul_def]; rfl) }
  have hker_Φ : Submodule.comap (maximalIdeal A ^ (m + k)).subtype (I' * maximalIdeal A ^ k) ≤
      LinearMap.ker Φ := by
    intro a ha
    rw [LinearMap.mem_ker]
    have ha_mem : a.1 ∈ I' * maximalIdeal A ^ k := ha
    have h1 : gx a ∈ Ix := by
      have hprod : algebraMap A Bx a.1 ∈ (I' * maximalIdeal A ^ k).map (algebraMap A Bx) :=
        Ideal.mem_map_of_mem _ ha_mem
      rw [Ideal.map_mul, hmap_x, Ideal.map_pow] at hprod
      have hmk : (maximalIdeal A).map (algebraMap A Bx) ^ k ≤
          Ideal.span {algebraMap A Bx x ^ k} := by
        rw [← Ideal.span_singleton_pow]
        refine ideal_pow_mono ?_ k
        rw [← hxy, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨w, hw | hw, rfl⟩
        · rw [hw]; exact Ideal.mem_span_singleton_self _
        · rw [hw, hyt]; exact Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _)
      have hprod2 : algebraMap A Bx a.1 ∈ Ideal.span {algebraMap A Bx x ^ (m + k)} * Ix := by
        have hle : Ideal.span {algebraMap A Bx x ^ m} * Ix *
            ((maximalIdeal A).map (algebraMap A Bx) ^ k) ≤
            Ideal.span {algebraMap A Bx x ^ (m + k)} * Ix := by
          calc Ideal.span {algebraMap A Bx x ^ m} * Ix *
                ((maximalIdeal A).map (algebraMap A Bx) ^ k)
              ≤ Ideal.span {algebraMap A Bx x ^ m} * Ix * Ideal.span {algebraMap A Bx x ^ k} :=
                  Ideal.mul_mono_right hmk
            _ = Ideal.span {algebraMap A Bx x ^ m} * Ideal.span {algebraMap A Bx x ^ k} * Ix := by
                  rw [mul_assoc, mul_comm Ix, ← mul_assoc]
            _ = Ideal.span {algebraMap A Bx x ^ (m + k)} * Ix := by
                  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]
        exact hle hprod
      obtain ⟨w, hwIx, hweq⟩ := Ideal.mem_span_singleton_mul.mp hprod2
      exact (hgx_eq a w hweq) ▸ hwIx
    have h2 : gy a ∈ Iy := by
      have hprod : algebraMap A By a.1 ∈ (I' * maximalIdeal A ^ k).map (algebraMap A By) :=
        Ideal.mem_map_of_mem _ ha_mem
      rw [Ideal.map_mul, hmap_y, Ideal.map_pow] at hprod
      have hmk : (maximalIdeal A).map (algebraMap A By) ^ k ≤
          Ideal.span {algebraMap A By y ^ k} := by
        rw [← Ideal.span_singleton_pow]
        refine ideal_pow_mono ?_ k
        rw [← hyx, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨w, hw | hw, rfl⟩
        · rw [hw]; exact Ideal.mem_span_singleton_self _
        · rw [hw, hxs]; exact Ideal.mul_mem_right s _ (Ideal.mem_span_singleton_self _)
      have hprod2 : algebraMap A By a.1 ∈ Ideal.span {algebraMap A By y ^ (m + k)} * Iy := by
        have hle : Ideal.span {algebraMap A By y ^ m} * Iy *
            ((maximalIdeal A).map (algebraMap A By) ^ k) ≤
            Ideal.span {algebraMap A By y ^ (m + k)} * Iy := by
          calc Ideal.span {algebraMap A By y ^ m} * Iy *
                ((maximalIdeal A).map (algebraMap A By) ^ k)
              ≤ Ideal.span {algebraMap A By y ^ m} * Iy * Ideal.span {algebraMap A By y ^ k} :=
                  Ideal.mul_mono_right hmk
            _ = Ideal.span {algebraMap A By y ^ m} * Ideal.span {algebraMap A By y ^ k} * Iy := by
                  rw [mul_assoc, mul_comm Iy, ← mul_assoc]
            _ = Ideal.span {algebraMap A By y ^ (m + k)} * Iy := by
                  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]
        exact hle hprod
      obtain ⟨w, hwIy, hweq⟩ := Ideal.mem_span_singleton_mul.mp hprod2
      exact (hgy_eq a w hweq) ▸ hwIy
    exact Prod.ext
      ((Ideal.Quotient.eq_zero_iff_mem).mpr h1)
      ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ h2))
  have hΦ_mon : ∀ (i : ℕ) (hi : i ≤ m + k),
      let a : ↥(maximalIdeal A ^ (m + k)) :=
        ⟨x ^ (m + k - i) * y ^ i, by
          have hpow : (m + k - i) + i = m + k := Nat.sub_add_cancel hi
          have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm (m + k - i)) (Ideal.pow_mem_pow hym i)
          rwa [← pow_add, hpow] at h1⟩
      Φ a = (mkIx (t ^ i), mkIy (s ^ (m + k - i))) := by
    intro i hi a
    have h1 : gx a = t ^ i := hgx_eq a (t ^ i) (by
      change algebraMap A Bx x ^ (m + k) * t ^ i = algebraMap A Bx (x ^ (m + k - i) * y ^ i)
      rw [map_mul, map_pow, map_pow, hyt, mul_pow]
      have hpow : (m + k - i) + i = m + k := Nat.sub_add_cancel hi
      calc algebraMap A Bx x ^ (m + k) * t ^ i
          = algebraMap A Bx x ^ ((m + k - i) + i) * t ^ i := by rw [hpow]
        _ = algebraMap A Bx x ^ (m + k - i) * (algebraMap A Bx x ^ i * t ^ i) := by
              rw [pow_add, mul_assoc])
    have h2 : gy a = s ^ (m + k - i) := hgy_eq a (s ^ (m + k - i)) (by
      change algebraMap A By y ^ (m + k) * s ^ (m + k - i) =
        algebraMap A By (x ^ (m + k - i) * y ^ i)
      rw [map_mul, map_pow, map_pow, hxs, mul_pow]
      have hpow : (m + k - i) + i = m + k := Nat.sub_add_cancel hi
      calc algebraMap A By y ^ (m + k) * s ^ (m + k - i)
          = algebraMap A By y ^ ((m + k - i) + i) * s ^ (m + k - i) := by rw [hpow]
        _ = (algebraMap A By y ^ (m + k - i) * algebraMap A By y ^ i) * s ^ (m + k - i) := by
              rw [pow_add]
        _ = algebraMap A By y ^ (m + k - i) * s ^ (m + k - i) * algebraMap A By y ^ i := by
              rw [mul_right_comm])
    exact Prod.ext
      (by change mkIx (gx a) = mkIx (t ^ i); rw [h1])
      (by change mkIy (gy a) = mkIy (s ^ (m + k - i)); rw [h2])
  have hΦ_surj : Function.Surjective Φ := by
    have hleft : ∀ z : Bx ⧸ Ix, (z, (0 : By_inf ⧸ Iy_inf)) ∈ LinearMap.range Φ := by
      intro z
      obtain ⟨c, rfl⟩ := hBx_span z
      have hgen : ∀ i : Fin D,
          (mkIx (t ^ i.1), (0 : By_inf ⧸ Iy_inf)) ∈ LinearMap.range Φ := fun i ↦ by
        have hi : i.1 ≤ m + k := by dsimp [k]; omega
        have hge : E ≤ m + k - i.1 := by dsimp [k]; omega
        let a : ↥(maximalIdeal A ^ (m + k)) :=
          ⟨x ^ (m + k - i.1) * y ^ i.1, by
            have hpow : (m + k - i.1) + i.1 = m + k := Nat.sub_add_cancel hi
            have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hxm (m + k - i.1))
              (Ideal.pow_mem_pow hym i.1)
            rwa [← pow_add, hpow] at h1⟩
        refine ⟨a, ?_⟩
        rw [hΦ_mon i.1 hi]
        congr 1
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
        change Ideal.Quotient.mk Iy_inf (algebraMap By By_inf (s ^ (m + k - i.1))) = 0
        rw [hj, (algebraMap By By_inf).map_pow, pow_add]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Iy_inf.mul_mem_right _ hsE_inf)
      have heq : (∑ i : Fin D, c i • mkIx (t ^ i.1), (0 : By_inf ⧸ Iy_inf)) =
          ∑ i : Fin D, c i • (mkIx (t ^ i.1), (0 : By_inf ⧸ Iy_inf)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      change (∑ i : Fin D, c i • mkIx (t ^ i.1), (0 : By_inf ⧸ Iy_inf)) ∈ LinearMap.range Φ
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hgen i)
    have hright : ∀ w : By_inf ⧸ Iy_inf, ((0 : Bx ⧸ Ix), w) ∈ LinearMap.range Φ := by
      intro w
      obtain ⟨c, rfl⟩ := hBy_inf_span w
      have hgen : ∀ j : Fin E,
          ((0 : Bx ⧸ Ix), mkIy (s ^ j.1)) ∈ LinearMap.range Φ := fun j ↦ by
        have hj : m + k - j.1 ≤ m + k := Nat.sub_le _ _
        have hsub : m + k - (m + k - j.1) = j.1 := by dsimp [k]; omega
        have hΦa := hΦ_mon (m + k - j.1) hj
        have hmem1 : (mkIx (t ^ (m + k - j.1)), mkIy (s ^ j.1)) ∈ LinearMap.range Φ :=
          ⟨_, hΦa.trans (by rw [hsub])⟩
        have hmem2 := hleft (mkIx (t ^ (m + k - j.1)))
        have hsub' := Submodule.sub_mem (LinearMap.range Φ) hmem1 hmem2
        simpa using hsub'
      have heq : ((0 : Bx ⧸ Ix), ∑ j : Fin E, c j • mkIy (s ^ j.1)) =
          ∑ j : Fin E, c j • ((0 : Bx ⧸ Ix), mkIy (s ^ j.1)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      change ((0 : Bx ⧸ Ix), ∑ j : Fin E, c j • mkIy (s ^ j.1)) ∈ LinearMap.range Φ
      rw [heq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hgen j)
    intro ⟨z, w⟩
    simpa using Submodule.add_mem (LinearMap.range Φ) (hleft z) (hright w)
  have hBy_inf_le : localQuotientLength Iy M_inf ≤ Module.length A (By_inf ⧸ Iy_inf) :=
    length_restrictScalars_le A By_inf (By_inf ⧸ Iy_inf)
  have hΦ_len : Module.length A (Bx ⧸ Ix) + Module.length A (By_inf ⧸ Iy_inf) ≤
      Module.length A (↥(maximalIdeal A ^ (m + k)) ⧸
        Submodule.comap (maximalIdeal A ^ (m + k)).subtype (I' * maximalIdeal A ^ k)) := by
    rw [← Module.length_prod, ← (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).length_eq]
    exact TauCeti.length_quotient_anti hker_Φ
  exact (add_le_add le_rfl hBy_inf_le).trans hΦ_len

/-- **Zariski's local blowup colength drop**: in a 2D regular local ring `(A, 𝔪 = (x, y))` with
an `𝔪`-primary ideal `I'` of order `m`, the weak transform `I'_x` on the `x`-chart has finitely
many primes containing it (all maximal), and the sum of local quotient lengths over all points
of `V(I'_1)` in `Bl_𝔪(Spec A)` lying over `𝔪` (all `P ∈ V(I'_x)` on the `x`-chart together with
the infinity point `M_∞ = infinityIdeal hxy` on the `y`-chart) is strictly smaller than
`ℓ_A(A / I')`. -/
theorem blowup_weakTransform_colength_lt (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) {I' : Ideal A}
    (hI' : I'.radical = maximalIdeal A) :
    let m := I'.localOrder.toNat
    let Bx := (maximalIdeal A).affineBlowup x (Localization.Away x)
    let Ix := weakTransform x I' m
    let Iy := weakTransform y I' m
    have _ : (infinityIdeal hxy).IsPrime := (isMaximal_infinityIdeal hdim hxy).isPrime
    ∃ (hfin : {P : PrimeSpectrum Bx | Ix ≤ P.asIdeal}.Finite),
      (∑ P ∈ hfin.toFinset, localQuotientLength Ix P.asIdeal) +
        localQuotientLength Iy (infinityIdeal hxy) < Module.length A (A ⧸ I') := by
  classical
  intro m Bx Ix Iy hMinf_prime
  let By := (maximalIdeal A).affineBlowup y (Localization.Away y)
  have hxm : x ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal A := hxy ▸ Ideal.subset_span (by simp)
  have hyx : Ideal.span {y, x} = maximalIdeal A := by rw [Set.pair_comm]; exact hxy
  let t : Bx := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hym⟩
  let s : By := ⟨divBy x y, Ideal.divBy_mem_affineBlowup hxm⟩
  have _ : IsNoetherianRing Bx :=
    isNoetherianRing_of_surjective A[X] Bx (Polynomial.aeval t).toRingHom (aeval_divBy_surj hxy)
  have _ : (infinityIdeal hxy).IsMaximal := isMaximal_infinityIdeal hdim hxy
  have hI'0 : I' ≠ ⊥ := ne_bot_of_radical_eq_maximalIdeal hdim hI'
  have hfin_ord : I'.localOrder ≠ ⊤ := mt (Ideal.localOrder_eq_top_iff_eq_bot I').mp hI'0
  have hm_eq : (m : ℕ∞) = I'.localOrder := ENat.natCast_toNat hfin_ord
  have hI'le : I' ≤ maximalIdeal A ^ m := (Ideal.natCast_le_localOrder_iff I' m).mp hm_eq.le
  have hprin : ¬ (maximalIdeal A).IsPrincipal :=
    IsLocalRing.not_isPrincipal_maximalIdeal_of_one_lt_ringKrullDim (hdim ▸ by decide)
  have hx0 : x ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hxy
  have hy0 : y ≠ 0 := TauCeti.IsLocalRing.ne_zero_of_span_pair_eq_maximalIdeal hprin hyx
  have hpowx : Submonoid.powers x ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hx0) n
  have hpowy : Submonoid.powers y ≤ nonZeroDivisors A := by
    rintro _ ⟨n, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hy0) n
  have _ : IsDomain (Localization.Away x) := IsLocalization.isDomain_localization hpowx
  have _ : IsDomain (Localization.Away y) := IsLocalization.isDomain_localization hpowy
  have _ : IsDomain Bx := Subalgebra.isDomain Bx
  have _ : IsDomain By := Subalgebra.isDomain By
  have hrx0 : algebraMap A Bx x ≠ 0 := fun h0 ↦
    hx0 (IsLocalization.injective (Localization.Away x) hpowx
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hry0 : algebraMap A By y ≠ 0 := fun h0 ↦
    hy0 (IsLocalization.injective (Localization.Away y) hpowy
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  have hyt : algebraMap A Bx y = algebraMap A Bx x * t := by
    ext
    change algebraMap A (Localization.Away x) y =
      algebraMap A (Localization.Away x) x * divBy y x
    rw [algebraMap_mul_divBy]
  have hxs : algebraMap A By x = algebraMap A By y * s := by
    ext
    change algebraMap A (Localization.Away y) x =
      algebraMap A (Localization.Away y) y * divBy x y
    rw [algebraMap_mul_divBy]
  obtain ⟨D, hBx_span⟩ := weakTransform_xChart_span hdim hxy hI'
  obtain ⟨hP_max, hfin⟩ := weakTransform_xChart_finite hdim hxy hI'
  have hBx_len_ge := sum_localQuotientLength_le (A := A) Ix hP_max hfin
  obtain ⟨e₀, N, G, hG_not, hyN, hsGN⟩ := weakTransform_yChart_witness hdim hxy hI'
  obtain ⟨hsE_inf, hBy_inf_span⟩ :=
    infinity_span_of_witness (A := A) (By := By) (M_inf := infinityIdeal hxy) (Iy := Iy)
      rfl hG_not hyN hsGN (aeval_divBy_surj hyx)
  have hΦ_len := blowup_length_drop_of_charts (A := A) (Bx := Bx) (By := By)
    hxy (m := m) (M_inf := infinityIdeal hxy) hrx0 hry0 hyt hxs
    (map_eq_span_pow_mul_weakTransform hxy hI'le)
    (map_eq_span_pow_mul_weakTransform hyx hI'le)
    hBx_span hsE_inf hBy_inf_span
  have hzar := length_maximalIdeal_pow_quotient_mul_le hdim hI'
  refine ⟨hfin, ?_⟩
  calc (∑ P ∈ hfin.toFinset, localQuotientLength Ix P.asIdeal) +
        localQuotientLength Iy (infinityIdeal hxy)
      ≤ Module.length A (Bx ⧸ Ix) + localQuotientLength Iy (infinityIdeal hxy) :=
          add_le_add hBx_len_ge le_rfl
    _ ≤ Module.length A (↥(maximalIdeal A ^ (m + (D + (e₀ * N + N + 1)))) ⧸
          Submodule.comap (maximalIdeal A ^ (m + (D + (e₀ * N + N + 1)))).subtype
            (I' * maximalIdeal A ^ (D + (e₀ * N + N + 1)))) := hΦ_len
    _ ≤ Module.length A
          (↥(maximalIdeal A ^ m) ⧸ Submodule.comap (maximalIdeal A ^ m).subtype I') :=
          hzar.1 (D + (e₀ * N + N + 1))
    _ < Module.length A (A ⧸ I') := hzar.2

end

end AlgebraicGeometry
