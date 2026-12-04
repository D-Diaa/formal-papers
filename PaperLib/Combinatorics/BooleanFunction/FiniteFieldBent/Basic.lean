module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import PaperLib.FieldTheory.Finite.PlanarFunction.Basic
public import Mathlib.Algebra.Group.ForwardDiff

import PaperLib.Algebra.Group.ForwardDifference
import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Finite-Field Forward Differences, Planar Functions, and Bent Functions

This module develops foundational theory for finite-field forward difference identities,
perfect nonlinear and planar functions, bent functions over finite fields, and the equivalence
between bentness and perfect nonlinearity:

1. **Forward difference identities (`fwdDiff`)**:
   additive sum linearity, value-shift invariance, homomorphism shift, increment negation, and
   increment cocycle and telescoping identities (`fwdDiff_add_increment`,
   `fwdDiff_sum_increment`, `fwdDiff_nsmul_increment`) complementing Mathlib's
   `Mathlib.Algebra.Group.ForwardDiff` and `PaperLib.Algebra.Group.ForwardDifference`.
2. **Perfect nonlinear and planar functions (`PaperLib.FiniteField.IsPerfectNonlinear`,
   `PaperLib.Function.IsPlanar`)**:
   uniform fiber cardinality `Nat.card {x // fwdDiff a f x = y} = |F| ^ (d - 1)` for
   `a ≠ 0`, bridge to `Finset.filter` cardinality, invariance under additive automorphisms,
   translations, constants, additive homomorphisms, and nonzero scaling, affine nonexistence,
   `d = 1` equivalence `isPlanar_iff_isPerfectNonlinear` with `PaperLib.Function.IsPlanar` from
   `PaperLib.FieldTheory.Finite.PlanarFunction.Basic`, translation/negation/affine-nonexistence
   laws for `PaperLib.Function.IsPlanar`, characteristic-`2` impossibility
   (`not_isPlanar_of_char_eq_two`), and odd-characteristic quadratic witnesses
   (`isPlanar_sq_iff_char_ne_two`, `isPerfectNonlinear_quadNormSq_of_char_ne_two`).
3. **Bent functions and PN–bent equivalence (`PaperLib.FiniteField.IsBent`)**:
   flatness of exponential sums `‖∑ x, χ (f x - x ⬝ᵥ m)‖ = |F| ^ (d / 2)` for all nontrivial
   additive characters `χ ≠ 1`, normalized Fourier reformulation via
   `PaperLib.FiniteFieldDistance.vecFourier`, character-scaling (`IsBent.sum_mulShift`), affine and
   additive-automorphism invariance, the Wiener–Khinchin autocorrelation identity
   (`sum_norm_addChar_sq_mul_eq`), the unconditional equivalence `isBent_iff_isPerfectNonlinear`
   across all finite fields and dimensions `d : ℕ`, the `d = 1` specialization
   `isPlanar_iff_isBent`, and odd-characteristic quadratic bentness
   (`isBent_quadNormSq_of_char_ne_two`).

## Main declarations

- `PaperLib.FiniteField.fwdDiff_sum`, `PaperLib.FiniteField.fwdDiff_const_add`,
  `PaperLib.FiniteField.fwdDiff_add_const`, `PaperLib.FiniteField.fwdDiff_add_addMonoidHom`,
  `PaperLib.FiniteField.fwdDiff_neg_increment`, `PaperLib.FiniteField.fwdDiff_add_increment`,
  `PaperLib.FiniteField.fwdDiff_sum_increment`, `PaperLib.FiniteField.fwdDiff_nsmul_increment`.
- `PaperLib.FiniteField.IsPerfectNonlinear`, `PaperLib.FiniteField.isPerfectNonlinear_iff`,
  `PaperLib.FiniteField.isPerfectNonlinear_iff_card_filter`,
  `PaperLib.FiniteField.isPerfectNonlinear_fin_zero`,
  `PaperLib.FiniteField.IsPerfectNonlinear.comp_addEquiv`,
  `PaperLib.FiniteField.IsPerfectNonlinear.postcomp_addEquiv`,
  `PaperLib.FiniteField.IsPerfectNonlinear.comp_add_right`,
  `PaperLib.FiniteField.IsPerfectNonlinear.add_addMonoidHom`,
  `PaperLib.FiniteField.IsPerfectNonlinear.add_const`,
  `PaperLib.FiniteField.IsPerfectNonlinear.const_add`,
  `PaperLib.FiniteField.IsPerfectNonlinear.neg`,
  `PaperLib.FiniteField.IsPerfectNonlinear.smul`,
  `PaperLib.FiniteField.not_isPerfectNonlinear_addMonoidHom`,
  `PaperLib.FiniteField.not_isPerfectNonlinear_const`,
  `PaperLib.FiniteField.isPerfectNonlinear_quadNormSq_of_char_ne_two`.
- `PaperLib.FiniteField.isPlanar_iff_isPerfectNonlinear`,
  `PaperLib.FiniteField.isPlanar_comp_add_right`, `PaperLib.FiniteField.isPlanar_neg`,
  `PaperLib.FiniteField.not_isPlanar_addMonoidHom`, `PaperLib.FiniteField.not_isPlanar_const`,
  `PaperLib.FiniteField.isPlanar_sq_of_char_ne_two`,
  `PaperLib.FiniteField.not_isPlanar_of_char_eq_two`,
  `PaperLib.FiniteField.isPlanar_sq_iff_char_ne_two`.
- `PaperLib.FiniteField.IsBent`, `PaperLib.FiniteField.isBent_iff`,
  `PaperLib.FiniteField.isBent_iff_norm_sq`, `PaperLib.FiniteField.isBent_iff_norm_eq_sqrt`,
  `PaperLib.FiniteField.vecFourier_comp_addChar_apply`,
  `PaperLib.FiniteField.isBent_iff_norm_vecFourier`, `PaperLib.FiniteField.isBent_fin_zero`,
  `PaperLib.FiniteField.IsBent.sum_mulShift`, `PaperLib.FiniteField.IsBent.smul`,
  `PaperLib.FiniteField.IsBent.add_const`, `PaperLib.FiniteField.IsBent.const_add`,
  `PaperLib.FiniteField.IsBent.neg`, `PaperLib.FiniteField.IsBent.comp_add_right`,
  `PaperLib.FiniteField.IsBent.add_dotProduct`, `PaperLib.FiniteField.IsBent.add_linearMap`,
  `PaperLib.FiniteField.sum_norm_addChar_sq_mul_eq`,
  `PaperLib.FiniteField.isBent_iff_isPerfectNonlinear`,
  `PaperLib.FiniteField.isPlanar_iff_isBent`,
  `PaperLib.FiniteField.IsBent.comp_addEquiv`,
  `PaperLib.FiniteField.IsBent.postcomp_addEquiv`,
  `PaperLib.FiniteField.not_isBent_const`,
  `PaperLib.FiniteField.not_isBent_fin_one_of_char_eq_two`,
  `PaperLib.FiniteField.isBent_quadNormSq_of_char_ne_two`.

## References

- R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511525926`.
- G. L. Mullen and D. Panario, *Handbook of Finite Fields*, Chapman and Hall/CRC, 2013,
  `doi:10.1201/b15006`.
- O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A (1976),
  `doi:10.1016/0097-3165(76)90024-8`.
- P. Dembowski and T. G. Ostrom, *Planes of order $n$ with collineation groups of order $n^2$*,
  Math. Z. (1968), `doi:10.1007/bf01111042`.
- R. S. Coulter and R. W. Matthews, *Planar functions and planes of Lenz–Barlotti Class II*,
  Des. Codes Cryptogr. (1997), `doi:10.1023/a:1008292303803`.
-/

public section

namespace PaperLib.FiniteField

/-! ### 1. Forward difference identities -/

section ForwardDiff

section AddCommMonoid

variable {V F : Type*} [AddCommMonoid V] [AddCommGroup F]

/-- `fwdDiff` commutes with finite sums of functions. -/
theorem fwdDiff_sum {ι : Type*} (a : V) (s : Finset ι) (f : ι → V → F) :
    fwdDiff a (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff a (f i) := by
  ext x; simp only [fwdDiff_apply, Finset.sum_apply, Finset.sum_sub_distrib]

/-- Adding a constant on the left does not change `fwdDiff`. -/
theorem fwdDiff_const_add (a : V) (c : F) (f : V → F) :
    fwdDiff a (fun x ↦ c + f x) = fwdDiff a f := by
  ext x; simp only [fwdDiff_apply]; abel

/-- Adding a constant on the right does not change `fwdDiff`. -/
theorem fwdDiff_add_const (a : V) (f : V → F) (c : F) :
    fwdDiff a (fun x ↦ f x + c) = fwdDiff a f := by
  ext x; simp only [fwdDiff_apply]; abel

/-- Adding an additive homomorphism `ℓ : V →+ F` shifts `fwdDiff a f` by `ℓ a`. -/
theorem fwdDiff_add_addMonoidHom (a : V) (f : V → F) (ℓ : V →+ F) (x : V) :
    fwdDiff a (fun y ↦ f y + ℓ y) x = fwdDiff a f x + ℓ a := by
  simp only [fwdDiff_apply, map_add]; abel

/-- Two-increment cocycle identity for `fwdDiff`. -/
theorem fwdDiff_add_increment (a b : V) (f : V → F) (x : V) :
    fwdDiff (a + b) f x = fwdDiff a f x + fwdDiff b f (x + a) := by
  simp only [fwdDiff_apply, add_assoc]; abel

/-- Telescoping expansion of `fwdDiff` at a finite-range sum of increments. -/
theorem fwdDiff_sum_increment (a : ℕ → V) (n : ℕ) (f : V → F) (x : V) :
    fwdDiff (∑ i ∈ Finset.range n, a i) f x =
      ∑ i ∈ Finset.range n, fwdDiff (a i) f (x + ∑ j ∈ Finset.range i, a j) := by
  induction n with
  | zero => simp [fwdDiff_apply]
  | succ n ih =>
    rw [Finset.sum_range_succ, fwdDiff_add_increment, ih, Finset.sum_range_succ]

/-- Telescoping expansion of `fwdDiff` at an `ℕ`-multiple `n • a`. -/
theorem fwdDiff_nsmul_increment (n : ℕ) (a : V) (f : V → F) (x : V) :
    fwdDiff (n • a) f x = ∑ k ∈ Finset.range n, fwdDiff a f (x + k • a) := by
  simpa [Finset.sum_const, Finset.card_range] using
    fwdDiff_sum_increment (fun _ ↦ a) n f x

end AddCommMonoid

section AddCommGroup

variable {V F : Type*} [AddCommGroup V] [AddCommGroup F]

/-- Negating the increment reflects and shifts `fwdDiff`. -/
theorem fwdDiff_neg_increment (a : V) (f : V → F) (x : V) :
    fwdDiff (-a) f x = -fwdDiff a f (x - a) := by
  simp only [fwdDiff_apply, sub_add_cancel]
  rw [← sub_eq_add_neg]; abel

end AddCommGroup

end ForwardDiff

/-! ### 2. Perfect nonlinear and planar functions -/

section PerfectNonlinear

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- A function `f : (Fin d → F) → F` over a finite field `F` is *perfect nonlinear* (PN) if for
every nonzero increment `a : Fin d → F` and every `y : F`, the fiber
`{x : Fin d → F // fwdDiff a f x = y}` has exact cardinality `|F| ^ (d - 1)`. -/
@[expose]
def IsPerfectNonlinear (f : (Fin d → F) → F) : Prop :=
  ∀ ⦃a : Fin d → F⦄, a ≠ 0 → ∀ y : F,
    Nat.card {x : Fin d → F // fwdDiff a f x = y} = Fintype.card F ^ (d - 1)

@[grind =]
theorem isPerfectNonlinear_iff {f : (Fin d → F) → F} :
    IsPerfectNonlinear f ↔
      ∀ ⦃a : Fin d → F⦄, a ≠ 0 → ∀ y : F,
        Nat.card {x : Fin d → F // fwdDiff a f x = y} = Fintype.card F ^ (d - 1) :=
  Iff.rfl

/-- Characterization of `PaperLib.FiniteField.IsPerfectNonlinear` via `Finset.filter` cardinality
when `[DecidableEq F]` is available. -/
theorem isPerfectNonlinear_iff_card_filter [DecidableEq F] {f : (Fin d → F) → F} :
    IsPerfectNonlinear f ↔
      ∀ ⦃a : Fin d → F⦄, a ≠ 0 → ∀ y : F,
        (Finset.univ.filter fun x : Fin d → F ↦ fwdDiff a f x = y).card =
          Fintype.card F ^ (d - 1) := by
  refine forall₂_congr fun a _ ↦ forall_congr' fun y ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every function on `Fin 0 → F` is vacuously perfect nonlinear. -/
theorem isPerfectNonlinear_fin_zero (f : (Fin 0 → F) → F) : IsPerfectNonlinear f :=
  fun a ha ↦ absurd (Subsingleton.elim a 0) ha

/-- Precomposing with an additive automorphism preserves
`PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.comp_addEquiv {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f)
    (e : (Fin d → F) ≃+ (Fin d → F)) :
    IsPerfectNonlinear (f ∘ e) := by
  intro a ha y
  have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (h0.trans (map_zero e).symm))
  have hbij : {x : Fin d → F // fwdDiff a (f ∘ e) x = y} ≃
      {z : Fin d → F // fwdDiff (e a) f z = y} :=
    Equiv.subtypeEquiv e.toEquiv fun x ↦ by simp [fwdDiff_apply, map_add]
  rw [Nat.card_congr hbij]
  exact hf hea y

/-- Postcomposing with an additive automorphism of `F` preserves
`PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.postcomp_addEquiv {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f)
    (e : F ≃+ F) :
    IsPerfectNonlinear (e ∘ f) := by
  intro a ha y
  have hbij : {x : Fin d → F // fwdDiff a (e ∘ f) x = y} ≃
      {x : Fin d → F // fwdDiff a f x = e.symm y} :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [Function.comp_apply, fwdDiff_apply, ← map_sub]
      exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  rw [Nat.card_congr hbij]
  exact hf ha (e.symm y)

/-- Argument translation preserves `PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.comp_add_right {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f)
    (b : Fin d → F) :
    IsPerfectNonlinear (fun x ↦ f (x + b)) := by
  intro a ha y
  have hbij : {x : Fin d → F // fwdDiff a (fun x ↦ f (x + b)) x = y} ≃
      {z : Fin d → F // fwdDiff a f z = y} :=
    Equiv.subtypeEquiv (Equiv.addRight b) fun x ↦ by
      simp [fwdDiff_apply, add_right_comm]
  rw [Nat.card_congr hbij]
  exact hf ha y

/-- Adding an additive homomorphism `ℓ : (Fin d → F) →+ F` preserves
`PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.add_addMonoidHom {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f)
    (ℓ : (Fin d → F) →+ F) :
    IsPerfectNonlinear (fun x ↦ f x + ℓ x) := by
  intro a ha y
  have hbij : {x : Fin d → F // fwdDiff a (fun x ↦ f x + ℓ x) x = y} ≃
      {x : Fin d → F // fwdDiff a f x = y - ℓ a} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [fwdDiff_add_addMonoidHom]; exact eq_sub_iff_add_eq.symm
  rw [Nat.card_congr hbij]
  exact hf ha (y - ℓ a)

/-- Adding a constant on the right preserves `PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.add_const {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f) (c : F) :
    IsPerfectNonlinear (fun x ↦ f x + c) := by
  intro a ha y; simpa [fwdDiff_add_const] using hf ha y

/-- Adding a constant on the left preserves `PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.const_add {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f) (c : F) :
    IsPerfectNonlinear (fun x ↦ c + f x) := by
  intro a ha y; simpa [fwdDiff_const_add] using hf ha y

/-- Negation preserves `PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.neg {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f) :
    IsPerfectNonlinear (-f) :=
  hf.postcomp_addEquiv (AddEquiv.neg F)

/-- Multiplication by a nonzero scalar preserves `PaperLib.FiniteField.IsPerfectNonlinear`. -/
theorem IsPerfectNonlinear.smul {f : (Fin d → F) → F} (hf : IsPerfectNonlinear f)
    {c : F} (hc : c ≠ 0) :
    IsPerfectNonlinear (c • f) := by
  let e : F ≃+ F :=
    { toFun := (c * ·)
      invFun := (c⁻¹ * ·)
      left_inv := fun y ↦ by simp [hc]
      right_inv := fun y ↦ by simp [hc]
      map_add' := fun x y ↦ mul_add c x y }
  have hcf : c • f = e ∘ f := by
    ext x
    simp [e]
  rw [hcf]
  exact hf.postcomp_addEquiv e

/-- In positive dimension `1 ≤ d`, no additive homomorphism `(Fin d → F) →+ F` is perfect
nonlinear. -/
theorem not_isPerfectNonlinear_addMonoidHom (hd : 1 ≤ d) (ℓ : (Fin d → F) →+ F) :
    ¬ IsPerfectNonlinear ℓ := by
  classical
  intro hpn
  let a : Fin d → F := Pi.single ⟨0, hd⟩ 1
  have ha : a ≠ 0 := fun h0 ↦ by
    have h1 : a ⟨0, hd⟩ = 0 := by rw [h0]; rfl
    simp [a] at h1
  obtain ⟨y, hy⟩ := exists_ne (ℓ a)
  have hcard := hpn ha y
  have hemp : IsEmpty {x : Fin d → F // fwdDiff a ℓ x = y} :=
    ⟨fun ⟨x, hx⟩ ↦ hy (by simpa [fwdDiff_apply, map_add] using hx.symm)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hcard
  exact pow_ne_zero (d - 1) Fintype.card_ne_zero hcard.symm

/-- In positive dimension `1 ≤ d`, no constant function on `Fin d → F` is perfect nonlinear. -/
theorem not_isPerfectNonlinear_const (hd : 1 ≤ d) (c : F) :
    ¬ IsPerfectNonlinear (fun _ : Fin d → F ↦ c) := by
  intro hpn
  have h0 : IsPerfectNonlinear (0 : (Fin d → F) → F) := by
    simpa [Pi.zero_def] using hpn.add_const (-c)
  exact not_isPerfectNonlinear_addMonoidHom hd (0 : (Fin d → F) →+ F) h0

/-- Over any finite field of odd characteristic (`ringChar F ≠ 2`), the standard quadratic norm
`PaperLib.FiniteFieldDistance.quadNormSq` on `Fin d → F` is perfect nonlinear for every `d : ℕ`. -/
theorem isPerfectNonlinear_quadNormSq_of_char_ne_two (hF : ringChar F ≠ 2) (d : ℕ) :
    IsPerfectNonlinear (PaperLib.FiniteFieldDistance.quadNormSq (F := F) (d := d)) := by
  classical
  intro a ha y
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have h2a : 2 * a i₀ ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) hi₀
  let c : F := (2 * a i₀)⁻¹
  let ι := {i : Fin d // i ≠ i₀}
  have hdot_split : ∀ x : Fin d → F, x ⬝ᵥ a = x i₀ * a i₀ + ∑ j : ι, x j.1 * a j.1 := by
    intro x
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun k ↦ x k * a k) (Finset.mem_univ i₀)]
    congr 1
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  let lift : (ι → F) → (Fin d → F) := fun z i ↦
    if hi : i = i₀
    then c * (y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1)
    else z ⟨i, hi⟩
  have hlift_diff : ∀ z : ι → F,
      fwdDiff a PaperLib.FiniteFieldDistance.quadNormSq (lift z) = y := by
    intro z
    rw [fwdDiff_apply, PaperLib.FiniteFieldDistance.quadNormSq_add, hdot_split]
    have h0 : lift z i₀ =
        c * (y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1) := by
      simp [lift]
    have hrest : ∑ j : ι, lift z j.1 * a j.1 = ∑ j : ι, z j * a j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [lift, j.2]
    rw [h0, hrest]
    have h2ac :
        2 * (c * (y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1) *
          a i₀) = y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1 := by
      calc 2 * (c * (y - PaperLib.FiniteFieldDistance.quadNormSq a -
              2 * ∑ j : ι, z j * a j.1) * a i₀)
          = ((2 * a i₀) * c) *
              (y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1) := by ring
        _ = y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, z j * a j.1 := by
              rw [mul_inv_cancel₀ h2a, one_mul]
    rw [mul_add, h2ac]; ring
  let heq :
      {x : Fin d → F // fwdDiff a PaperLib.FiniteFieldDistance.quadNormSq x = y} ≃ (ι → F) :=
    { toFun := fun ⟨x, _⟩ j ↦ x j.1
      invFun := fun z ↦ ⟨lift z, hlift_diff z⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hx' := hx
          rw [fwdDiff_apply, PaperLib.FiniteFieldDistance.quadNormSq_add, hdot_split] at hx'
          have hlin : (2 * a i) * x i =
              y - PaperLib.FiniteFieldDistance.quadNormSq a - 2 * ∑ j : ι, x j.1 * a j.1 := by
            linear_combination hx'
          have hsol : x i = c * (y - PaperLib.FiniteFieldDistance.quadNormSq a -
              2 * ∑ j : ι, x j.1 * a j.1) := by
            calc x i = c * ((2 * a i) * x i) := by
                    rw [← mul_assoc, inv_mul_cancel₀ h2a, one_mul]
              _ = _ := by rw [hlin]
          simpa [lift] using hsol.symm
        · simp [lift, hi]
      right_inv := fun z ↦ by ext j; simp [lift, j.2] }
  rw [Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  congr 1
  have hcard_erase : Fintype.card ι = (Finset.univ.erase i₀).card :=
    Fintype.card_of_subtype (Finset.univ.erase i₀) fun _ ↦ by simp [Finset.mem_erase]
  rw [hcard_erase, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin]

end PerfectNonlinear

section Planar

/-- A function `f : F → F` over a finite field `F` is planar iff its one-variable lift
`fun x : Fin 1 → F ↦ f (x 0)` is perfect nonlinear. -/
theorem isPlanar_iff_isPerfectNonlinear {F : Type*} [Field F] [Fintype F] (f : F → F) :
    Function.IsPlanar f ↔ IsPerfectNonlinear (fun x : Fin 1 → F ↦ f (x 0)) := by
  classical
  let e : (Fin 1 → F) ≃ F := Equiv.funUnique (Fin 1) F
  constructor
  · intro hf a ha y
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
    have hbij : {x : Fin 1 → F // fwdDiff a (fun z ↦ f (z 0)) x = y} ≃
        {u : F // fwdDiff (a 0) f u = y} :=
      Equiv.subtypeEquiv e fun x ↦ by simp [fwdDiff_apply, e]
    rw [Nat.card_congr hbij, Nat.sub_self, pow_zero]
    have hsurj := (hf.bijective ha0).surjective y
    have hinj := (hf.bijective ha0).injective
    have : Unique {u : F // fwdDiff (a 0) f u = y} :=
      ⟨⟨⟨hsurj.choose, hsurj.choose_spec⟩⟩, fun ⟨u, hu⟩ ↦
        Subtype.ext (hinj (hu.trans hsurj.choose_spec.symm))⟩
    exact Nat.card_unique
  · intro hpn
    rw [Function.isPlanar_iff]
    intro a ha
    have ha' : (fun _ : Fin 1 ↦ a) ≠ 0 := fun h0 ↦ ha (congrFun h0 0)
    have hfib : ∀ y : F, Nat.card {u : F // fwdDiff a f u = y} = 1 := by
      intro y
      have hbij : {u : F // fwdDiff a f u = y} ≃
          {x : Fin 1 → F // fwdDiff (fun _ ↦ a) (fun z ↦ f (z 0)) x = y} :=
        Equiv.subtypeEquiv e.symm fun u ↦ by simp [fwdDiff_apply, e]
      rw [Nat.card_congr hbij, hpn ha' y, Nat.sub_self, pow_zero]
    constructor
    · intro u₁ u₂ hu
      have hcard1 := hfib (fwdDiff a f u₁)
      rw [Nat.card_eq_fintype_card] at hcard1
      have hsub : Subsingleton {u : F // fwdDiff a f u = fwdDiff a f u₁} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨u₁, rfl⟩ ⟨u₂, hu.symm⟩)
    · intro y
      have hpos : 0 < Nat.card {u : F // fwdDiff a f u = y} := by
        rw [hfib y]; exact Nat.one_pos
      obtain ⟨⟨u, hu⟩⟩ := Nat.card_pos_iff.mp hpos
      exact ⟨u, hu⟩

/-- Argument translation preserves `PaperLib.Function.IsPlanar`. -/
theorem isPlanar_comp_add_right {E : Type*} [AddCommGroup E] {f : E → E}
    (hf : Function.IsPlanar f) (b : E) :
    Function.IsPlanar (fun x ↦ f (x + b)) := by
  rw [Function.isPlanar_iff]
  intro a ha
  change _root_.Function.Bijective (fwdDiff a (fun x ↦ f (x + b)))
  rw [fwdDiff_shift]
  exact (hf.bijective ha).comp (Equiv.addRight b).bijective

/-- Negation preserves `PaperLib.Function.IsPlanar`. -/
theorem isPlanar_neg {E : Type*} [AddCommGroup E] {f : E → E}
    (hf : Function.IsPlanar f) :
    Function.IsPlanar (-f) := by
  rw [Function.isPlanar_iff]
  intro a ha
  change _root_.Function.Bijective (fwdDiff a (-f))
  rw [fwdDiff_neg]
  exact (Equiv.neg E).bijective.comp (hf.bijective ha)

/-- No additive endomorphism `ℓ : E →+ E` of a nontrivial abelian group `E` is planar. -/
theorem not_isPlanar_addMonoidHom {E : Type*} [AddCommGroup E] [Nontrivial E] (ℓ : E →+ E) :
    ¬ Function.IsPlanar ℓ := by
  intro hp
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (ℓ a)
  obtain ⟨x, hx⟩ := (hp.bijective ha).surjective y
  exact hy (by simpa [map_add] using hx.symm)

/-- No constant function on a nontrivial abelian group `E` is planar. -/
theorem not_isPlanar_const {E : Type*} [AddCommGroup E] [Nontrivial E] (c : E) :
    ¬ Function.IsPlanar (fun _ : E ↦ c) := by
  intro hp
  have h0 : Function.IsPlanar (0 : E → E) := by
    simpa [Pi.zero_def] using hp.add_const (-c)
  exact not_isPlanar_addMonoidHom (0 : E →+ E) h0

/-- Over any field `F` with `ringChar F ≠ 2`, the squaring map `x ↦ x ^ 2` is planar. -/
theorem isPlanar_sq_of_char_ne_two {F : Type*} [Field F] (hF : ringChar F ≠ 2) :
    Function.IsPlanar (fun x : F ↦ x ^ 2) := by
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using
    Polynomial.isPlanar_iff_function.mp
      (isPlanar_X_sq_of_two_ne_zero (Ring.two_ne_zero hF))

/-- Over any field `F` of characteristic `2`, no function `f : F → F` is planar. -/
theorem not_isPlanar_of_char_eq_two {F : Type*} [Field F] (hF : ringChar F = 2) (f : F → F) :
    ¬ Function.IsPlanar f := by
  have : CharP F 2 := ringChar.of_eq hF
  exact not_isPlanar_of_char_two f

/-- The squaring map `x ↦ x ^ 2` on a field `F` is planar iff `ringChar F ≠ 2`. -/
theorem isPlanar_sq_iff_char_ne_two {F : Type*} [Field F] :
    Function.IsPlanar (fun x : F ↦ x ^ 2) ↔ ringChar F ≠ 2 :=
  ⟨fun hp h2 ↦ not_isPlanar_of_char_eq_two h2 (fun x ↦ x ^ 2) hp,
   isPlanar_sq_of_char_ne_two⟩

end Planar

/-! ### 3. Bent functions over finite fields and PN–bent equivalence -/

section Bent

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

omit [Fintype F] in
private lemma norm_addChar_apply [Finite F] (χ : AddChar F ℂ) (u : F) : ‖χ u‖ = 1 := by
  have hsq : (‖χ u‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.mul_conj', ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have hsqR : ‖χ u‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact hsq)
  nlinarith [norm_nonneg (χ u)]

/-- A function `f : (Fin d → F) → F` over a finite field `F` is *bent* if for every nontrivial
additive character `χ : AddChar F ℂ` (`χ ≠ 1`) and every frequency `m : Fin d → F`,
`‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)`. -/
@[expose]
def IsBent (f : (Fin d → F) → F) : Prop :=
  ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
    ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)

@[grind =]
theorem isBent_iff {f : (Fin d → F) → F} :
    IsBent f ↔
      ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
        ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) :=
  Iff.rfl

/-- Squared-norm characterization of `PaperLib.FiniteField.IsBent`. -/
theorem isBent_iff_norm_sq {f : (Fin d → F) → F} :
    IsBent f ↔
      ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
        ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ ^ 2 = (Fintype.card F : ℝ) ^ d := by
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hpow : ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (Fintype.card F : ℝ) ^ d := by
    rw [← Real.rpow_natCast ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hq]
    have hexp : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  refine forall₃_congr fun χ _ m ↦ ?_
  rw [← hpow]
  exact ⟨fun h ↦ by rw [h], fun h ↦
    (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq _)).mp h⟩

/-- Square-root characterization of `PaperLib.FiniteField.IsBent`. -/
theorem isBent_iff_norm_eq_sqrt {f : (Fin d → F) → F} :
    IsBent f ↔
      ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
        ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ = Real.sqrt ((Fintype.card F : ℝ) ^ d) := by
  rw [isBent_iff_norm_sq]
  refine forall₃_congr fun χ _ m ↦ ?_
  exact ⟨fun h ↦ ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr h.symm).symm,
    fun h ↦ ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mp h.symm).symm⟩

/-- Normalized Fourier transform of `x ↦ e (f x)` in terms of `∑ x, e (f x - x ⬝ᵥ m)`. -/
theorem vecFourier_comp_addChar_apply (e : AddChar F ℂ) (f : (Fin d → F) → F) (m : Fin d → F) :
    PaperLib.FiniteFieldDistance.vecFourier e (fun x ↦ e (f x)) m =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, e (f x - x ⬝ᵥ m) := by
  rw [PaperLib.FiniteFieldDistance.vecFourier_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← e.map_add_eq_mul, ← sub_eq_add_neg]

/-- Normalized Fourier characterization of `PaperLib.FiniteField.IsBent`. -/
theorem isBent_iff_norm_vecFourier {f : (Fin d → F) → F} :
    IsBent f ↔
      ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
        ‖PaperLib.FiniteFieldDistance.vecFourier χ (fun x ↦ χ (f x)) m‖ =
          (Fintype.card F : ℝ) ^ (-(d : ℝ) / 2) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : ((Fintype.card F : ℝ) ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d hq.ne')
  have hrpow : ((Fintype.card F : ℝ) ^ d)⁻¹ * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) =
      (Fintype.card F : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) d, ← Real.rpow_neg hq.le,
      ← Real.rpow_add hq]
    congr 1; ring
  refine forall₃_congr fun χ _ m ↦ ?_
  rw [vecFourier_comp_addChar_apply, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact ⟨fun h ↦ by rw [h, hrpow], fun h ↦ mul_left_cancel₀ hq_ne (h.trans hrpow.symm)⟩

/-- Every function on `Fin 0 → F` is bent. -/
theorem isBent_fin_zero (f : (Fin 0 → F) → F) : IsBent f := by
  intro χ _ m; simp

/-- Character-scaling invariance of bentness: if `f` is bent, then for any nontrivial `χ ≠ 1` and
nonzero `c : F`, `‖∑ x, χ (c * f x - x ⬝ᵥ m)‖ = |F| ^ (d / 2)`. -/
theorem IsBent.sum_mulShift {f : (Fin d → F) → F} (hf : IsBent f)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {c : F} (hc : c ≠ 0) (m : Fin d → F) :
    ‖∑ x : Fin d → F, χ (c * f x - x ⬝ᵥ m)‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
  have hχc : χ.mulShift c ≠ 1 := AddChar.IsPrimitive.of_ne_one hχ hc
  have heq : ∀ x : Fin d → F,
      χ (c * f x - x ⬝ᵥ m) = (χ.mulShift c) (f x - x ⬝ᵥ (c⁻¹ • m)) := fun x ↦ by
    rw [AddChar.mulShift_apply]
    congr 1
    rw [dotProduct_smul, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  simp_rw [heq]
  exact hf (χ.mulShift c) hχc (c⁻¹ • m)

/-- Multiplying a bent function by a nonzero scalar `c : F` preserves
`PaperLib.FiniteField.IsBent`. -/
theorem IsBent.smul {f : (Fin d → F) → F} (hf : IsBent f) {c : F} (hc : c ≠ 0) :
    IsBent (c • f) :=
  fun _ hχ m ↦ hf.sum_mulShift hχ hc m

/-- Adding a constant on the right preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.add_const {f : (Fin d → F) → F} (hf : IsBent f) (c : F) :
    IsBent (fun x ↦ f x + c) := by
  intro χ hχ m
  have heq : ∑ x : Fin d → F, χ (f x + c - x ⬝ᵥ m) =
      χ c * ∑ x : Fin d → F, χ (f x - x ⬝ᵥ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← χ.map_add_eq_mul]; congr 1; ring
  rw [heq, norm_mul, norm_addChar_apply, one_mul]
  exact hf χ hχ m

/-- Adding a constant on the left preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.const_add {f : (Fin d → F) → F} (hf : IsBent f) (c : F) :
    IsBent (fun x ↦ c + f x) := by
  simpa only [add_comm c] using hf.add_const c

/-- Negation preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.neg {f : (Fin d → F) → F} (hf : IsBent f) : IsBent (-f) := by
  simpa only [neg_one_smul] using hf.smul (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))

/-- Argument translation preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.comp_add_right {f : (Fin d → F) → F} (hf : IsBent f) (b : Fin d → F) :
    IsBent (fun x ↦ f (x + b)) := by
  intro χ hχ m
  have hre : ∑ x : Fin d → F, χ (f (x + b) - x ⬝ᵥ m) =
      χ (b ⬝ᵥ m) * ∑ y : Fin d → F, χ (f y - y ⬝ᵥ m) := by
    rw [Fintype.sum_equiv (Equiv.addRight b)
      (fun x ↦ χ (f (x + b) - x ⬝ᵥ m))
      (fun y ↦ χ (f y - (y - b) ⬝ᵥ m))
      (fun x ↦ by simp)]
    have hsplit : ∀ y : Fin d → F, χ (f y - (y - b) ⬝ᵥ m) = χ (b ⬝ᵥ m) * χ (f y - y ⬝ᵥ m) :=
      fun y ↦ by rw [← χ.map_add_eq_mul]; congr 1; rw [sub_dotProduct]; ring
    simp_rw [hsplit, ← Finset.mul_sum]
  rw [hre, norm_mul, norm_addChar_apply, one_mul]
  exact hf χ hχ m

/-- Adding a linear dot-product term `x ↦ x ⬝ᵥ v` preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.add_dotProduct {f : (Fin d → F) → F} (hf : IsBent f) (v : Fin d → F) :
    IsBent (fun x ↦ f x + x ⬝ᵥ v) := by
  intro χ hχ m
  have heq : ∑ x : Fin d → F, χ (f x + x ⬝ᵥ v - x ⬝ᵥ m) =
      ∑ x : Fin d → F, χ (f x - x ⬝ᵥ (m - v)) :=
    Finset.sum_congr rfl fun x _ ↦ by congr 1; rw [dotProduct_sub]; ring
  rw [heq]
  exact hf χ hχ (m - v)

/-- Adding an `F`-linear functional `L : (Fin d → F) →ₗ[F] F` preserves
`PaperLib.FiniteField.IsBent`. -/
theorem IsBent.add_linearMap {f : (Fin d → F) → F} (hf : IsBent f)
    (L : (Fin d → F) →ₗ[F] F) :
    IsBent (fun x ↦ f x + L x) := by
  classical
  let v : Fin d → F := fun i ↦ L (Pi.single i 1)
  have hL : ∀ x : Fin d → F, L x = x ⬝ᵥ v := fun x ↦ by
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp [dotProduct, v, smul_eq_mul]
  simp_rw [hL]
  exact hf.add_dotProduct v

/-- **Wiener–Khinchin autocorrelation identity**: for any nontrivial additive character `χ ≠ 1`,
`f : (Fin d → F) → F`, and `a : Fin d → F`,
`∑ m, ‖∑ x, χ (f x - x ⬝ᵥ m)‖ ^ 2 * χ (a ⬝ᵥ m) = |F| ^ d * ∑ y, χ (fwdDiff a f y)`. -/
theorem sum_norm_addChar_sq_mul_eq {χ : AddChar F ℂ} (hχ : χ ≠ 1) (f : (Fin d → F) → F)
    (a : Fin d → F) :
    ∑ m : Fin d → F, (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 * χ (a ⬝ᵥ m) =
      (Fintype.card F : ℂ) ^ d * ∑ y : Fin d → F, χ (fwdDiff a f y) := by
  classical
  have hχp : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  have hnorm : ∀ m : Fin d → F,
      (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 =
        (∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)) * (∑ y : Fin d → F, χ (-(f y - y ⬝ᵥ m))) := by
    intro m
    rw [← Complex.mul_conj', map_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ (AddChar.map_neg_eq_conj χ (f y - y ⬝ᵥ m)).symm
  simp_rw [hnorm]
  calc ∑ m : Fin d → F,
        ((∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)) * (∑ y : Fin d → F, χ (-(f y - y ⬝ᵥ m)))) *
          χ (a ⬝ᵥ m)
      = ∑ m : Fin d → F, ∑ x : Fin d → F, ∑ y : Fin d → F,
          χ (f x - f y) * χ (m ⬝ᵥ (a + y - x)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
        congr 1
        rw [dotProduct_sub, dotProduct_add, dotProduct_comm m a, dotProduct_comm m y,
          dotProduct_comm m x]
        ring
    _ = ∑ y : Fin d → F, ∑ x : Fin d → F,
          χ (f x - f y) * ∑ m : Fin d → F, χ (m ⬝ᵥ (a + y - x)) := by
        rw [Finset.sum_comm]
        have hstep : ∑ x : Fin d → F, ∑ m : Fin d → F, ∑ y : Fin d → F,
              χ (f x - f y) * χ (m ⬝ᵥ (a + y - x)) =
            ∑ x : Fin d → F, ∑ y : Fin d → F,
              χ (f x - f y) * ∑ m : Fin d → F, χ (m ⬝ᵥ (a + y - x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hstep, Finset.sum_comm]
    _ = (Fintype.card F : ℂ) ^ d * ∑ y : Fin d → F, χ (fwdDiff a f y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcond : ∀ x : Fin d → F, (a + y - x = 0) ↔ (x = y + a) := fun x ↦ by
          rw [sub_eq_zero, add_comm a y, eq_comm]
        simp_rw [PaperLib.FiniteFieldDistance.sum_addChar_dotProduct_eq_ite hχp _, hcond, mul_ite,
          mul_zero]
        simp [fwdDiff_apply, mul_comm]

private lemma norm_sq_eq_iff_sum_fwdDiff_eq_zero {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (f : (Fin d → F) → F) :
    (∀ m : Fin d → F, ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ ^ 2 = (Fintype.card F : ℝ) ^ d) ↔
      ∀ ⦃a : Fin d → F⦄, a ≠ 0 → ∑ y : Fin d → F, χ (fwdDiff a f y) = 0 := by
  classical
  have hχp : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  have hq : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  constructor
  · intro hnorm a ha
    have hwk := sum_norm_addChar_sq_mul_eq hχ f a
    have hnormC : ∀ m : Fin d → F,
        (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 = (Fintype.card F : ℂ) ^ d :=
      fun m ↦ by exact_mod_cast hnorm m
    simp_rw [hnormC, ← Finset.mul_sum] at hwk
    have hsum0 : ∑ m : Fin d → F, χ (a ⬝ᵥ m) = 0 := by
      simp_rw [dotProduct_comm a _]
      simpa [ha] using PaperLib.FiniteFieldDistance.sum_addChar_dotProduct_eq_ite hχp a
    rw [hsum0, mul_zero] at hwk
    exact mul_eq_zero.mp hwk.symm |>.resolve_left hq
  · intro hdiff m₀
    have hall : ∀ a : Fin d → F,
        ∑ m : Fin d → F, (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 * χ (a ⬝ᵥ m) =
          if a = 0 then (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ) ^ d else 0 := by
      intro a
      rw [sum_norm_addChar_sq_mul_eq hχ f a]
      split_ifs with ha
      · subst ha; simp [fwdDiff_apply]
      · rw [hdiff ha, mul_zero]
    have hinv :
        ∑ a : Fin d → F,
          (∑ m : Fin d → F, (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 * χ (a ⬝ᵥ m)) *
            χ (-(a ⬝ᵥ m₀)) =
          (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ) ^ d := by
      simp_rw [hall, ite_mul, zero_mul]; simp
    have hlhs :
        ∑ a : Fin d → F,
          (∑ m : Fin d → F, (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 * χ (a ⬝ᵥ m)) *
            χ (-(a ⬝ᵥ m₀)) =
          (Fintype.card F : ℂ) ^ d * (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m₀)‖ : ℂ) ^ 2 := by
      calc ∑ a : Fin d → F,
            (∑ m : Fin d → F, (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 * χ (a ⬝ᵥ m)) *
              χ (-(a ⬝ᵥ m₀))
          = ∑ m : Fin d → F,
              (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ : ℂ) ^ 2 *
                ∑ a : Fin d → F, χ (a ⬝ᵥ (m - m₀)) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_assoc, ← χ.map_add_eq_mul, dotProduct_sub, sub_eq_add_neg]
        _ = (Fintype.card F : ℂ) ^ d * (‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m₀)‖ : ℂ) ^ 2 := by
            simp_rw [PaperLib.FiniteFieldDistance.sum_addChar_dotProduct_eq_ite hχp _]
            simp [sub_eq_zero, mul_comm]
    rw [hlhs] at hinv
    exact Complex.ofReal_injective (by simpa using mul_left_cancel₀ hq hinv)

private lemma forall_addChar_sum_eq_zero_iff_natCard (hd : 1 ≤ d) (g : (Fin d → F) → F) :
    (∀ (χ : AddChar F ℂ), χ ≠ 1 → ∑ y : Fin d → F, χ (g y) = 0) ↔
      ∀ c : F, Nat.card {y : Fin d → F // g y = c} = Fintype.card F ^ (d - 1) := by
  classical
  constructor
  · intro hsum c₀
    let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
    have hep : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
    have hdbl :
        ∑ t : F, e (-(t * c₀)) * ∑ y : Fin d → F, e (t * g y) = (Fintype.card F : ℂ) ^ d := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      have hrest :
          ∑ t ∈ Finset.univ.erase (0 : F), e (-(t * c₀)) * ∑ y : Fin d → F, e (t * g y) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have h0 : ∑ y : Fin d → F, e (t * g y) = 0 := by
            simpa [AddChar.mulShift_apply] using
              hsum (e.mulShift t) (hep (Finset.mem_erase.mp ht).1)
          rw [h0, mul_zero]
      simp [hrest]
    have hswap :
        ∑ t : F, e (-(t * c₀)) * ∑ y : Fin d → F, e (t * g y) =
          (Fintype.card F : ℂ) *
            ((Finset.univ.filter fun y : Fin d → F ↦ g y = c₀).card : ℂ) := by
      calc ∑ t : F, e (-(t * c₀)) * ∑ y : Fin d → F, e (t * g y)
          = ∑ y : Fin d → F, ∑ t : F, e (t * (g y - c₀)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← e.map_add_eq_mul]; congr 1; ring
        _ = ∑ y : Fin d → F, (if g y - c₀ = 0 then (Fintype.card F : ℂ) else 0) :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [AddChar.sum_mulShift (g y - c₀) hep]
              split_ifs <;> simp
        _ = (Fintype.card F : ℂ) *
              ((Finset.univ.filter fun y : Fin d → F ↦ g y = c₀).card : ℂ) := by
            simp_rw [sub_eq_zero]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
    rw [hdbl] at hswap
    have hnat : Fintype.card F * (Finset.univ.filter fun y : Fin d → F ↦ g y = c₀).card =
        Fintype.card F ^ d := by exact_mod_cast hswap.symm
    have hpow : Fintype.card F ^ d = Fintype.card F * Fintype.card F ^ (d - 1) := by
      nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ']
    rw [hpow] at hnat
    have hcard := Nat.eq_of_mul_eq_mul_left Fintype.card_pos hnat
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro hfib χ hχ
    have hgroup : ∑ y : Fin d → F, χ (g y) =
        ∑ c : F, ((Finset.univ.filter fun y : Fin d → F ↦ g y = c).card : ℂ) * χ c := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _)
        (fun y ↦ χ (g y))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : Fin d → F ↦ g y = c), χ (g y) =
          ∑ _y ∈ Finset.univ.filter (fun y : Fin d → F ↦ g y = c), χ c :=
        Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ c : F,
        (Finset.univ.filter fun y : Fin d → F ↦ g y = c).card = Fintype.card F ^ (d - 1) :=
      fun c ↦ by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hfib c
    simp_rw [hcard, ← Finset.mul_sum] at hgroup
    rw [hgroup, AddChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- **PN–bent equivalence**: over any finite field `F` and in any dimension `d : ℕ`, a function
`f : (Fin d → F) → F` is bent if and only if it is perfect nonlinear. -/
theorem isBent_iff_isPerfectNonlinear (f : (Fin d → F) → F) :
    IsBent f ↔ IsPerfectNonlinear f := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨fun _ ↦ isPerfectNonlinear_fin_zero f, fun _ ↦ isBent_fin_zero f⟩
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    rw [isBent_iff_norm_sq]
    calc (∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ m : Fin d → F,
            ‖∑ x : Fin d → F, χ (f x - x ⬝ᵥ m)‖ ^ 2 = (Fintype.card F : ℝ) ^ d)
        ↔ ∀ (χ : AddChar F ℂ), χ ≠ 1 → ∀ ⦃a : Fin d → F⦄, a ≠ 0 →
            ∑ y : Fin d → F, χ (fwdDiff a f y) = 0 :=
          forall₂_congr fun χ hχ ↦ norm_sq_eq_iff_sum_fwdDiff_eq_zero hχ f
      _ ↔ ∀ ⦃a : Fin d → F⦄, a ≠ 0 → ∀ (χ : AddChar F ℂ), χ ≠ 1 →
            ∑ y : Fin d → F, χ (fwdDiff a f y) = 0 :=
          ⟨fun h a ha χ hχ ↦ h χ hχ ha, fun h χ hχ a ha ↦ h ha χ hχ⟩
      _ ↔ IsPerfectNonlinear f := by
          rw [isPerfectNonlinear_iff]
          exact forall₂_congr fun a _ ↦
            forall_addChar_sum_eq_zero_iff_natCard hd1 (fwdDiff a f)

/-- Specialization of `isBent_iff_isPerfectNonlinear` to dimension `d = 1`: `f : F → F` is
planar if and only if `fun x : Fin 1 → F ↦ f (x 0)` is bent. -/
theorem isPlanar_iff_isBent (f : F → F) :
    Function.IsPlanar f ↔ IsBent (fun x : Fin 1 → F ↦ f (x 0)) :=
  (isPlanar_iff_isPerfectNonlinear f).trans (isBent_iff_isPerfectNonlinear _).symm

/-- Precomposing with an additive automorphism preserves `PaperLib.FiniteField.IsBent`. -/
theorem IsBent.comp_addEquiv {f : (Fin d → F) → F} (hf : IsBent f)
    (e : (Fin d → F) ≃+ (Fin d → F)) :
    IsBent (f ∘ e) :=
  (isBent_iff_isPerfectNonlinear _).mpr (((isBent_iff_isPerfectNonlinear f).mp hf).comp_addEquiv e)

/-- Postcomposing with an additive automorphism of `F` preserves
`PaperLib.FiniteField.IsBent`. -/
theorem IsBent.postcomp_addEquiv {f : (Fin d → F) → F} (hf : IsBent f) (e : F ≃+ F) :
    IsBent (e ∘ f) :=
  (isBent_iff_isPerfectNonlinear _).mpr
    (((isBent_iff_isPerfectNonlinear f).mp hf).postcomp_addEquiv e)

/-- In positive dimension `1 ≤ d`, no constant function on `Fin d → F` is bent. -/
theorem not_isBent_const (hd : 1 ≤ d) (c : F) :
    ¬ IsBent (fun _ : Fin d → F ↦ c) := by
  rw [isBent_iff_isPerfectNonlinear]
  exact not_isPerfectNonlinear_const hd c

/-- Over a finite field of characteristic `2`, no function on `Fin 1 → F` is bent. -/
theorem not_isBent_fin_one_of_char_eq_two (hF : ringChar F = 2) (f : (Fin 1 → F) → F) :
    ¬ IsBent f := by
  intro hb
  have heq : f = fun x : Fin 1 → F ↦ (fun u : F ↦ f (fun _ ↦ u)) (x 0) := by
    ext x; congr 1; ext i; fin_cases i; rfl
  rw [heq] at hb
  exact not_isPlanar_of_char_eq_two hF _ ((isPlanar_iff_isBent (fun u : F ↦ f (fun _ ↦ u))).mpr hb)

/-- Over any finite field of odd characteristic (`ringChar F ≠ 2`), the standard quadratic norm
`PaperLib.FiniteFieldDistance.quadNormSq` on `Fin d → F` is bent for every `d : ℕ`. -/
theorem isBent_quadNormSq_of_char_ne_two (hF : ringChar F ≠ 2) (d : ℕ) :
    IsBent (PaperLib.FiniteFieldDistance.quadNormSq (F := F) (d := d)) :=
  (isBent_iff_isPerfectNonlinear _).mpr (isPerfectNonlinear_quadNormSq_of_char_ne_two hF d)

end Bent

end PaperLib.FiniteField
