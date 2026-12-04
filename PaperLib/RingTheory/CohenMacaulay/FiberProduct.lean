module

public import PaperLib.RingTheory.LocalRing.Pullback
public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Fiber Products of Local Rings and Cohen–Macaulayness

Given commutative rings `R : Type u`, `S : Type v`, and `Q : Type w` across independent universes
with ring homomorphisms `f : R →+* Q` and `g : S →+* Q`, let `T = f.pullback g` be their fiber
product with projections `α = f.pullbackFst g : T →+* R` and `β = f.pullbackSnd g : T →+* S`.
Building directly on `PaperLib.RingTheory.LocalRing.Pullback` and
`Mathlib.RingTheory.LocalRing.Pullback`, this module establishes the structural, dimensional,
depth, and Cohen–Macaulay properties of fiber products (Ananthnarayan–Avramov–Moore, 2012):

1. **Kernels, ideal sum, and closed-point overlap**: `ker α ⊓ ker β = ⊥`, `ker α * ker β = ⊥`,
   `ker (f.comp α) = ker α ⊔ ker β`, `T ⧸ (ker α ⊔ ker β) ≃+* Q` for surjective `f, g`,
   `V(ker α) ∪ V(ker β) = Spec(T)`, and `V(ker α) ∩ V(ker β) = {closedPoint T}` when `T` is local
   and `Q` is a nontrivial Artinian ring.
2. **Krull dimension**: `ringKrullDim (f.pullback g) = max (ringKrullDim R) (ringKrullDim S)` for
   arbitrary commutative rings `R, S` and surjective `f, g` onto a semiring `Q`, specializing to
   `dim T = 1` when `dim R = dim S = 1`.
3. **Positive depth and Cohen–Macaulayness**: when `R, S` are Noetherian local rings with
   `1 ≤ depth R` and `1 ≤ depth S` and `f, g` are surjective onto a nontrivial Artinian ring `Q`,
   nilpotency of `𝔪_Q` gives `k > 0` with `𝔪_Q ^ k = ⊥`, so lifting regular `x ∈ 𝔪_R`, `y ∈ 𝔪_S`
   yields regular `(x ^ k, y ^ k) ∈ 𝔪_T` and `1 ≤ depth T`. Combined with `dim T = 1`, this gives
   `Module.IsCohenMacaulay T T` and `TauCeti.Ring.IsCohenMacaulay T`.
4. **Concrete and sharpness witnesses**: over any field `K` (and `ℚ`), `K⟦X⟧ ×_K K⟦X⟧` is a
   non-domain, 1-dimensional Cohen–Macaulay Noetherian local ring with `depth = 1`, `ker α ≠ ⊥`,
   `ker β ≠ ⊥`, and `ker α ⊔ ker β = 𝔪_T`; conversely, `K⟦X⟧ ×_K K[ε]` has `dim = 1` and
   `depth = 0`, showing sharpness of the `1 ≤ depth S` hypothesis.

## Main declarations

* `RingHom.ker_pullbackFst_inf_ker_pullbackSnd`, `RingHom.ker_pullbackFst_mul_ker_pullbackSnd`,
  `RingHom.ker_comp_pullbackFst_eq_sup`, `RingHom.quotientKerPullbackSupEquiv`,
  `RingHom.zeroLocus_ker_pullbackFst_union_ker_pullbackSnd`,
  `RingHom.zeroLocus_ker_pullbackFst_inter_ker_pullbackSnd`.
* `RingHom.ringKrullDim_pullback_eq_max`, `RingHom.ringKrullDim_pullback_eq_one`.
* `RingHom.exists_pow_mem_maximalIdeal_isSMulRegular_pullback`, `RingHom.one_le_depth_pullback`,
  `RingHom.isCohenMacaulay_self_pullback`, `RingHom.isCohenMacaulay_pullback`,
  `RingHom.isCohenMacaulay_pullback_of_isCohenMacaulay`.
* `PowerSeries.instIsLocalRingPullbackConstantCoeff`,
  `PowerSeries.ringKrullDim_pullback_constantCoeff`, `PowerSeries.depth_pullback_constantCoeff`,
  `PowerSeries.isCohenMacaulay_pullback_constantCoeff`,
  `PowerSeries.pullback_constantCoeff_rat_witness`,
  `PowerSeries.ringKrullDim_pullback_dualNumber`, `PowerSeries.depth_pullback_dualNumber`,
  `PowerSeries.not_isCohenMacaulay_pullback_dualNumber`,
  `PowerSeries.not_isCohenMacaulay_pullback_dualNumber_rat`.
-/

@[expose] public section

universe u v w

open scoped DualNumber PowerSeries

/-! ### 1. Kernels, ideal sum, and closed-point overlap -/

namespace RingHom

section RingKernels

variable {R : Type u} {S : Type v} {Q : Type w} [Ring R] [Ring S] [Semiring Q]
  (f : R →+* Q) (g : S →+* Q)

/-- The intersection of `ker (f.pullbackFst g)` and `ker (f.pullbackSnd g)` is zero. -/
theorem ker_pullbackFst_inf_ker_pullbackSnd :
    RingHom.ker (f.pullbackFst g) ⊓ RingHom.ker (f.pullbackSnd g) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ Ideal.mem_bot.mpr (Subtype.ext (Prod.ext hx.1 hx.2))

/-- The kernel of `f.comp (f.pullbackFst g) : f.pullback g →+* Q` equals
`ker (f.pullbackFst g) ⊔ ker (f.pullbackSnd g)`. -/
theorem ker_comp_pullbackFst_eq_sup :
    RingHom.ker (f.comp (f.pullbackFst g)) =
      RingHom.ker (f.pullbackFst g) ⊔ RingHom.ker (f.pullbackSnd g) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · have hfx : f x.1.1 = 0 := hx
    have hgx : g x.1.2 = 0 := by have h : f x.1.1 = g x.1.2 := x.2; rw [← h, hfx]
    let x₁ : f.pullback g := ⟨(0, x.1.2), by change f 0 = g x.1.2; rw [map_zero, hgx]⟩
    let x₂ : f.pullback g := ⟨(x.1.1, 0), by change f x.1.1 = g 0; rw [map_zero, hfx]⟩
    have hx_eq : x = x₁ + x₂ := Subtype.ext (Prod.ext (by simp [x₁, x₂]) (by simp [x₁, x₂]))
    rw [hx_eq]
    exact Submodule.add_mem_sup (show (x₁.1.1 : R) = 0 from rfl) (show (x₂.1.2 : S) = 0 from rfl)
  · intro x hx; change f (f.pullbackFst g x) = 0; rw [(hx : f.pullbackFst g x = 0), map_zero]
  · intro x hx
    change f x.1.1 = 0
    have hcomm : f x.1.1 = g x.1.2 := x.2
    have hxs : x.1.2 = 0 := hx
    rw [hcomm, hxs, map_zero]

end RingKernels

section CommRingKernels

variable {R : Type u} {S : Type v} {Q : Type w} [CommRing R] [CommRing S] [Semiring Q]
  (f : R →+* Q) (g : S →+* Q)

/-- The product of `ker (f.pullbackFst g)` and `ker (f.pullbackSnd g)` is zero. -/
theorem ker_pullbackFst_mul_ker_pullbackSnd :
    RingHom.ker (f.pullbackFst g) * RingHom.ker (f.pullbackSnd g) = ⊥ :=
  eq_bot_iff.mpr (Ideal.mul_le_inf.trans (f.ker_pullbackFst_inf_ker_pullbackSnd g).le)

/-- **Quotient by the kernel sum**: when `f : R →+* Q` and `g : S →+* Q` are surjective,
`(f.pullback g) ⧸ (ker (f.pullbackFst g) ⊔ ker (f.pullbackSnd g))` is canonically isomorphic to `Q`
via `x ↦ f x.1.1 = g x.1.2`. -/
noncomputable def quotientKerPullbackSupEquiv
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (f.pullback g) ⧸ (RingHom.ker (f.pullbackFst g) ⊔ RingHom.ker (f.pullbackSnd g)) ≃+* Q :=
  (Ideal.quotEquivOfEq (f.ker_comp_pullbackFst_eq_sup g).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (hf.comp (f.surjective_pullbackFst_of_surjective g hg)))

/-- Definitional unfolding of `RingHom.quotientKerPullbackSupEquiv`. -/
theorem quotientKerPullbackSupEquiv_def
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    f.quotientKerPullbackSupEquiv g hf hg =
      (Ideal.quotEquivOfEq (f.ker_comp_pullbackFst_eq_sup g).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (hf.comp (f.surjective_pullbackFst_of_surjective g hg))) := rfl

@[simp, grind =]
theorem quotientKerPullbackSupEquiv_mk
    (hf : Function.Surjective f) (hg : Function.Surjective g) (x : f.pullback g) :
    f.quotientKerPullbackSupEquiv g hf hg (Ideal.Quotient.mk _ x) = f x.1.1 := rfl

/-- Symmetric evaluation of `RingHom.quotientKerPullbackSupEquiv` via the second coordinate. -/
theorem quotientKerPullbackSupEquiv_mk_snd
    (hf : Function.Surjective f) (hg : Function.Surjective g) (x : f.pullback g) :
    f.quotientKerPullbackSupEquiv g hf hg (Ideal.Quotient.mk _ x) = g x.1.2 := x.2

@[simp, grind =]
theorem quotientKerPullbackSupEquiv_symm_apply_fst
    (hf : Function.Surjective f) (hg : Function.Surjective g) (x : f.pullback g) :
    (f.quotientKerPullbackSupEquiv g hf hg).symm (f x.1.1) = Ideal.Quotient.mk _ x :=
  (f.quotientKerPullbackSupEquiv g hf hg).symm_apply_apply (Ideal.Quotient.mk _ x)

/-- Inverse of `RingHom.quotientKerPullbackSupEquiv` on any matched pair `f r = g s`. -/
theorem quotientKerPullbackSupEquiv_symm_apply_mk
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {r : R} {s : S} (h : f r = g s) :
    (f.quotientKerPullbackSupEquiv g hf hg).symm (f r) =
      Ideal.Quotient.mk _ (⟨(r, s), h⟩ : f.pullback g) :=
  f.quotientKerPullbackSupEquiv_symm_apply_fst g hf hg ⟨(r, s), h⟩

/-- The closed subsets `V(ker (f.pullbackFst g))` and `V(ker (f.pullbackSnd g))` cover
`PrimeSpectrum (f.pullback g)`. -/
theorem zeroLocus_ker_pullbackFst_union_ker_pullbackSnd :
    PrimeSpectrum.zeroLocus (RingHom.ker (f.pullbackFst g) : Set (f.pullback g)) ∪
      PrimeSpectrum.zeroLocus (RingHom.ker (f.pullbackSnd g) : Set (f.pullback g)) =
    Set.univ := by
  rw [← PrimeSpectrum.zeroLocus_mul, f.ker_pullbackFst_mul_ker_pullbackSnd g,
    PrimeSpectrum.zeroLocus_bot]

end CommRingKernels

/-- **Closed-point overlap of the two branches**: when `f : R →+* Q` and `g : S →+* Q` are
surjective onto a nontrivial Artinian commutative ring `Q` and `f.pullback g` is local (as holds
automatically when `R` and `S` are local by `RingHom.isLocalRing_pullback_of_surjective`), the two
closed subsets `V(ker (f.pullbackFst g))` and `V(ker (f.pullbackSnd g))` meet precisely at the
unique closed point of `f.pullback g`. -/
theorem zeroLocus_ker_pullbackFst_inter_ker_pullbackSnd
    {R : Type u} {S : Type v} {Q : Type w} [CommRing R] [CommRing S] [CommRing Q]
    [Nontrivial Q] [IsArtinianRing Q] (f : R →+* Q) (g : S →+* Q) [IsLocalRing (f.pullback g)]
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    PrimeSpectrum.zeroLocus (RingHom.ker (f.pullbackFst g) : Set (f.pullback g)) ∩
      PrimeSpectrum.zeroLocus (RingHom.ker (f.pullbackSnd g) : Set (f.pullback g)) =
    {IsLocalRing.closedPoint (f.pullback g)} := by
  set I := RingHom.ker (f.pullbackFst g) ⊔ RingHom.ker (f.pullbackSnd g)
  rw [← PrimeSpectrum.zeroLocus_sup]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have e : ((f.pullback g) ⧸ I) ≃+* Q := f.quotientKerPullbackSupEquiv g hf hg
    have : IsArtinianRing ((f.pullback g) ⧸ I) := e.symm.surjective.isArtinianRing
    have : IsArtinianRing ((f.pullback g) ⧸ p.asIdeal) :=
      (Ideal.Quotient.factor_surjective hp).isArtinianRing
    have : IsDomain ((f.pullback g) ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
    have hmax : p.asIdeal.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
        (IsArtinianRing.isField_of_isDomain _)
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
  · subst hp
    refine IsLocalRing.le_maximalIdeal fun htop ↦ ?_
    have : Subsingleton ((f.pullback g) ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact not_subsingleton Q (f.quotientKerPullbackSupEquiv g hf hg).symm.toEquiv.subsingleton

/-! ### 2. Krull dimension of the fiber product -/

section KrullDimension

variable {R : Type u} {S : Type v} {Q : Type w} [CommRing R] [CommRing S] [Semiring Q]

private lemma length_le_ringKrullDim_of_surjective_of_ker_le {A B : Type*}
    [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
    (l : LTSeries (PrimeSpectrum A)) (hle : RingHom.ker φ ≤ l.head.asIdeal) :
    (l.length : WithBot ℕ∞) ≤ ringKrullDim B := by
  have hmem : ∀ i, l i ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ : Set A) := fun i ↦ by
    rw [PrimeSpectrum.mem_zeroLocus]
    exact le_trans hle (l.strictMono.monotone (Fin.zero_le i))
  let l' : LTSeries (PrimeSpectrum.zeroLocus (RingHom.ker φ : Set A)) :=
    ⟨l.length, fun i ↦ ⟨l i, hmem i⟩, fun i ↦ l.step i⟩
  have hlen : (l.length : WithBot ℕ∞) ≤
      Order.krullDim (PrimeSpectrum.zeroLocus (RingHom.ker φ : Set A)) :=
    le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (RingHom.ker φ : Set A)) ↦
      (s.length : WithBot ℕ∞)) l'
  rw [← ringKrullDim_quotient,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)] at hlen
  exact hlen

/-- **Krull dimension of a surjective fiber product**: for surjective ring homomorphisms
`f : R →+* Q` and `g : S →+* Q`, `ringKrullDim (f.pullback g) = max (ringKrullDim R)
(ringKrullDim S)`. This holds across independent universes with no locality or Noetherian
assumptions. -/
theorem ringKrullDim_pullback_eq_max (f : R →+* Q) (g : S →+* Q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ringKrullDim (f.pullback g) = max (ringKrullDim R) (ringKrullDim S) := by
  have hsurj₁ := f.surjective_pullbackFst_of_surjective g hg
  have hsurj₂ := f.surjective_pullbackSnd_of_surjective g hf
  refine le_antisymm ?_
    (max_le (ringKrullDim_le_of_surjective _ hsurj₁) (ringKrullDim_le_of_surjective _ hsurj₂))
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  have hmul : RingHom.ker (f.pullbackFst g) * RingHom.ker (f.pullbackSnd g) ≤ l.head.asIdeal := by
    rw [f.ker_pullbackFst_mul_ker_pullbackSnd g]; exact bot_le
  rcases l.head.isPrime.mul_le.mp hmul with h₁ | h₂
  · exact (length_le_ringKrullDim_of_surjective_of_ker_le _ hsurj₁ l h₁).trans (le_max_left _ _)
  · exact (length_le_ringKrullDim_of_surjective_of_ker_le _ hsurj₂ l h₂).trans (le_max_right _ _)

/-- **One-dimensional specialization**: if `f : R →+* Q` and `g : S →+* Q` are surjective and
`ringKrullDim R = 1` and `ringKrullDim S = 1`, then `ringKrullDim (f.pullback g) = 1`. -/
theorem ringKrullDim_pullback_eq_one (f : R →+* Q) (g : S →+* Q)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hR : ringKrullDim R = 1) (hS : ringKrullDim S = 1) :
    ringKrullDim (f.pullback g) = 1 := by
  rw [f.ringKrullDim_pullback_eq_max g hf hg, hR, hS, max_self]

end KrullDimension

/-! ### 3. Positive depth and Cohen–Macaulayness -/

section DepthAndCohenMacaulay

variable {R : Type u} {S : Type v} {Q : Type w} [CommRing R] [CommRing S] [CommRing Q]

private lemma isSMulRegular_pow {A : Type*} [CommRing A] {a : A}
    (ha : IsSMulRegular A a) (k : ℕ) : IsSMulRegular A (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; intro x y hxy; simpa using hxy
  | succ k ih =>
    rw [pow_succ]; intro x y hxy
    exact ha (ih (by simpa only [smul_eq_mul, mul_assoc] using hxy))

private lemma one_le_depth_of_isCohenMacaulay {A : Type*} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] (hdim : ringKrullDim A = 1) :
    1 ≤ IsLocalRing.depth (ModuleCat.of A A) := by
  have hcm : Module.IsCohenMacaulay A A :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›
  have h := hcm.depth_eq
  rw [Module.supportDim_self_eq_ringKrullDim, hdim] at h
  exact_mod_cast h.ge

/-- **Matched regular power in a local pullback over an Artinian base**: given local rings `R, S`,
surjective homomorphisms `f : R →+* Q` and `g : S →+* Q` onto a nontrivial Artinian ring `Q`, and
regular elements `x ∈ 𝔪_R` and `y ∈ 𝔪_S`, there exists `k > 0` such that `x ^ k ∈ ker f`,
`y ^ k ∈ ker g`, and `(x ^ k, y ^ k) ∈ maximalIdeal (f.pullback g)` is regular on `f.pullback g`. -/
theorem exists_pow_mem_maximalIdeal_isSMulRegular_pullback
    [IsLocalRing R] [IsLocalRing S] [Nontrivial Q] [IsArtinianRing Q]
    (f : R →+* Q) (g : S →+* Q) [IsLocalRing (f.pullback g)]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {x : R} (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hx_reg : IsSMulRegular R x)
    {y : S} (hy_mem : y ∈ IsLocalRing.maximalIdeal S) (hy_reg : IsSMulRegular S y) :
    ∃ (k : ℕ) (h : f (x ^ k) = g (y ^ k)),
      0 < k ∧ f (x ^ k) = 0 ∧ g (y ^ k) = 0 ∧
      (⟨(x ^ k, y ^ k), h⟩ : f.pullback g) ∈ IsLocalRing.maximalIdeal (f.pullback g) ∧
      IsSMulRegular (f.pullback g) (⟨(x ^ k, y ^ k), h⟩ : f.pullback g) := by
  have : IsLocalRing Q := IsLocalRing.of_surjective' f hf
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson Q
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.zero_eq_bot] at hk
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [Nat.eq_zero_of_not_pos hk0, pow_zero, Ideal.one_eq_top] at hk
    exact top_ne_bot hk
  have hfx : f x ∈ IsLocalRing.maximalIdeal Q :=
    show x ∈ (IsLocalRing.maximalIdeal Q).comap f by rwa [IsLocalRing.maximalIdeal_comap f]
  have hgy : g y ∈ IsLocalRing.maximalIdeal Q :=
    show y ∈ (IsLocalRing.maximalIdeal Q).comap g by rwa [IsLocalRing.maximalIdeal_comap g]
  have hfxk : f (x ^ k) = 0 := by
    rw [map_pow]; exact Ideal.mem_bot.mp (hk ▸ Ideal.pow_mem_pow hfx k)
  have hgyk : g (y ^ k) = 0 := by
    rw [map_pow]; exact Ideal.mem_bot.mp (hk ▸ Ideal.pow_mem_pow hgy k)
  refine ⟨k, hfxk.trans hgyk.symm, hk_pos, hfxk, hgyk, ?_, ?_⟩
  · rw [f.mem_maximalIdeal_pullback_iff_fst g]
    exact Ideal.pow_mem_of_mem _ hx_mem k hk_pos
  · intro z₁ z₂ hz
    exact Subtype.ext (Prod.ext
      (isSMulRegular_pow hx_reg k (congrArg (fun w : f.pullback g ↦ w.1.1) hz))
      (isSMulRegular_pow hy_reg k (congrArg (fun w : f.pullback g ↦ w.1.2) hz)))

/-- **Positive depth of a local fiber product**: if `R, S` are Noetherian local rings with
`1 ≤ depth R` and `1 ≤ depth S`, and `f : R →+* Q`, `g : S →+* Q` are surjective onto a nontrivial
Artinian ring `Q`, then `1 ≤ depth (f.pullback g)`. -/
theorem one_le_depth_pullback
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Nontrivial Q] [IsArtinianRing Q]
    (f : R →+* Q) (g : S →+* Q) [IsLocalRing (f.pullback g)]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hR : 1 ≤ IsLocalRing.depth (ModuleCat.of R R))
    (hS : 1 ≤ IsLocalRing.depth (ModuleCat.of S S)) :
    1 ≤ IsLocalRing.depth (ModuleCat.of (f.pullback g) (f.pullback g)) := by
  have : IsNoetherianRing (f.pullback g) :=
    (f.isNoetherianRing_pullback_iff g hf hg).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨rsR, hlenR, hmemR, hregR⟩ :=
    IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of R R) (n := 1) hR
  obtain ⟨rsS, hlenS, hmemS, hregS⟩ :=
    IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of S S) (n := 1) hS
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlenR
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlenS
  obtain ⟨k, hxy, -, -, -, ht_mem, ht_reg⟩ :=
    f.exists_pow_mem_maximalIdeal_isSMulRegular_pullback g hf hg
      (hmemR x (List.mem_singleton_self x))
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R x).mp hregR)
      (hmemS y (List.mem_singleton_self y))
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff S y).mp hregS)
  let t : f.pullback g := ⟨(x ^ k, y ^ k), hxy⟩
  rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
  exact le_sSup ⟨[t],
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff (f.pullback g) t).mpr ht_reg,
    fun r hr ↦ (List.mem_singleton.mp hr) ▸ ht_mem, by simp⟩

/-- **Module Cohen–Macaulayness of a one-dimensional local fiber product**: if `R, S` are
1-dimensional Noetherian local rings with `1 ≤ depth R` and `1 ≤ depth S`, and `f : R →+* Q`,
`g : S →+* Q` are surjective onto a nontrivial Artinian ring `Q`, then `f.pullback g` is
Cohen–Macaulay as a module over itself. -/
theorem isCohenMacaulay_self_pullback
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Nontrivial Q] [IsArtinianRing Q]
    (f : R →+* Q) (g : S →+* Q) [IsLocalRing (f.pullback g)]
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdimR : ringKrullDim R = 1) (hdimS : ringKrullDim S = 1)
    (hR : 1 ≤ IsLocalRing.depth (ModuleCat.of R R))
    (hS : 1 ≤ IsLocalRing.depth (ModuleCat.of S S)) :
    Module.IsCohenMacaulay (f.pullback g) (f.pullback g) := by
  have : IsNoetherianRing (f.pullback g) :=
    (f.isNoetherianRing_pullback_iff g hf hg).mpr ⟨inferInstance, inferInstance⟩
  rw [Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
    f.ringKrullDim_pullback_eq_one g hf hg hdimR hdimS]
  exact_mod_cast f.one_le_depth_pullback g hf hg hR hS

/-- **Ring Cohen–Macaulayness of a one-dimensional local fiber product**: under the hypotheses of
`RingHom.isCohenMacaulay_self_pullback`, `f.pullback g` is a Cohen–Macaulay ring in the sense of
`TauCeti.Ring.IsCohenMacaulay` without requiring an explicit `[IsLocalRing (f.pullback g)]`
binder. -/
theorem isCohenMacaulay_pullback
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Nontrivial Q] [IsArtinianRing Q]
    (f : R →+* Q) (g : S →+* Q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdimR : ringKrullDim R = 1) (hdimS : ringKrullDim S = 1)
    (hR : 1 ≤ IsLocalRing.depth (ModuleCat.of R R))
    (hS : 1 ≤ IsLocalRing.depth (ModuleCat.of S S)) :
    TauCeti.Ring.IsCohenMacaulay (f.pullback g) := by
  have : IsLocalRing (f.pullback g) := f.isLocalRing_pullback_of_surjective g hg
  have : IsNoetherianRing (f.pullback g) :=
    (f.isNoetherianRing_pullback_iff g hf hg).mpr ⟨inferInstance, inferInstance⟩
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
    (f.isCohenMacaulay_self_pullback g hf hg hdimR hdimS hR hS)

/-- **Cohen–Macaulay permanence for 1-dimensional local fiber products over an Artinian base**:
if `R, S` are 1-dimensional Cohen–Macaulay local rings and `f : R →+* Q`, `g : S →+* Q` are
surjective onto a nontrivial Artinian ring `Q`, then `f.pullback g` is Cohen–Macaulay. -/
theorem isCohenMacaulay_pullback_of_isCohenMacaulay
    [IsLocalRing R] [IsLocalRing S]
    [TauCeti.Ring.IsCohenMacaulay R] [TauCeti.Ring.IsCohenMacaulay S]
    [Nontrivial Q] [IsArtinianRing Q]
    (f : R →+* Q) (g : S →+* Q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdimR : ringKrullDim R = 1) (hdimS : ringKrullDim S = 1) :
    TauCeti.Ring.IsCohenMacaulay (f.pullback g) :=
  f.isCohenMacaulay_pullback g hf hg hdimR hdimS
    (one_le_depth_of_isCohenMacaulay hdimR) (one_le_depth_of_isCohenMacaulay hdimS)

end DepthAndCohenMacaulay

end RingHom

/-! ### 4. Concrete witnesses and depth-hypothesis sharpness -/

namespace PowerSeries

section Witness

private lemma constantCoeff_surjective {K : Type u} [CommSemiring K] :
    Function.Surjective (constantCoeff : K⟦X⟧ →+* K) := fun c ↦ ⟨C c, constantCoeff_C c⟩

private lemma one_le_depth_powerSeries (K : Type u) [Field K] :
    1 ≤ IsLocalRing.depth (ModuleCat.of K⟦X⟧ K⟦X⟧) := by
  have hX_mem : (X : K⟦X⟧) ∈ IsLocalRing.maximalIdeal K⟦X⟧ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]; simp
  have hX_reg : IsSMulRegular K⟦X⟧ (X : K⟦X⟧) :=
    IsSMulRegular.of_right_eq_zero_of_smul fun a ha ↦ by simpa [smul_eq_mul, X_ne_zero] using ha
  rw [IsLocalRing.depth_eq_sSup_length_isWeaklyRegular]
  exact le_sSup ⟨[X], (RingTheory.Sequence.isWeaklyRegular_singleton_iff K⟦X⟧ X).mpr hX_reg,
    fun r hr ↦ (List.mem_singleton.mp hr) ▸ hX_mem, by simp⟩

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` along `PowerSeries.constantCoeff` is a local ring. -/
instance instIsLocalRingPullbackConstantCoeff (K : Type u) [Field K] :
    IsLocalRing ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) :=
  (constantCoeff : K⟦X⟧ →+* K).isLocalRing_pullback_of_surjective _ constantCoeff_surjective

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` along `PowerSeries.constantCoeff` is a Noetherian ring. -/
theorem isNoetherianRing_pullback_constantCoeff (K : Type u) [Field K] :
    IsNoetherianRing ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) :=
  ((constantCoeff : K⟦X⟧ →+* K).isNoetherianRing_pullback_iff _
    constantCoeff_surjective constantCoeff_surjective).mpr ⟨inferInstance, inferInstance⟩

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` has Krull dimension `1`. -/
theorem ringKrullDim_pullback_constantCoeff (K : Type u) [Field K] :
    ringKrullDim ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) = 1 :=
  (constantCoeff : K⟦X⟧ →+* K).ringKrullDim_pullback_eq_one _
    constantCoeff_surjective constantCoeff_surjective
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` has depth `1`. -/
theorem depth_pullback_constantCoeff (K : Type u) [Field K] :
    IsLocalRing.depth
      (ModuleCat.of ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K))
        ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K))) = 1 := by
  have := isNoetherianRing_pullback_constantCoeff K
  refine le_antisymm ?_ ((constantCoeff : K⟦X⟧ →+* K).one_le_depth_pullback _
    constantCoeff_surjective constantCoeff_surjective
    (one_le_depth_powerSeries K) (one_le_depth_powerSeries K))
  have hle := IsLocalRing.depth_le_supportDim
    (R := (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K))
    (M := (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K))
  rw [Module.supportDim_self_eq_ringKrullDim, ringKrullDim_pullback_constantCoeff K] at hle
  exact_mod_cast hle

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` is Cohen–Macaulay as a module over itself. -/
theorem isCohenMacaulay_self_pullback_constantCoeff (K : Type u) [Field K] :
    Module.IsCohenMacaulay
      ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K))
      ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) :=
  (constantCoeff : K⟦X⟧ →+* K).isCohenMacaulay_self_pullback _
    constantCoeff_surjective constantCoeff_surjective
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)
    (one_le_depth_powerSeries K) (one_le_depth_powerSeries K)

/-- For any field `K`, `K⟦X⟧ ×_K K⟦X⟧` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_pullback_constantCoeff (K : Type u) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
      ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) :=
  (constantCoeff : K⟦X⟧ →+* K).isCohenMacaulay_pullback _
    constantCoeff_surjective constantCoeff_surjective
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)
    (IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧)
    (one_le_depth_powerSeries K) (one_le_depth_powerSeries K)

/-- In `K⟦X⟧ ×_K K⟦X⟧`, the kernel of the first projection is nonzero (witnessed by `(0, X)`). -/
theorem ker_pullbackFst_constantCoeff_ne_bot (K : Type u) [Field K] :
    RingHom.ker ((constantCoeff : K⟦X⟧ →+* K).pullbackFst (constantCoeff : K⟦X⟧ →+* K)) ≠ ⊥ := by
  intro hbot
  let z : (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K) :=
    ⟨(0, X), by change constantCoeff (0 : K⟦X⟧) = constantCoeff (X : K⟦X⟧); simp⟩
  have hmem : z ∈ RingHom.ker
      ((constantCoeff : K⟦X⟧ →+* K).pullbackFst (constantCoeff : K⟦X⟧ →+* K)) := rfl
  rw [hbot, Ideal.mem_bot] at hmem
  exact X_ne_zero (congrArg (fun w ↦ w.1.2) hmem)

/-- In `K⟦X⟧ ×_K K⟦X⟧`, the kernel of the second projection is nonzero (witnessed by `(X, 0)`). -/
theorem ker_pullbackSnd_constantCoeff_ne_bot (K : Type u) [Field K] :
    RingHom.ker ((constantCoeff : K⟦X⟧ →+* K).pullbackSnd (constantCoeff : K⟦X⟧ →+* K)) ≠ ⊥ := by
  intro hbot
  let z : (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K) :=
    ⟨(X, 0), by change constantCoeff (X : K⟦X⟧) = constantCoeff (0 : K⟦X⟧); simp⟩
  have hmem : z ∈ RingHom.ker
      ((constantCoeff : K⟦X⟧ →+* K).pullbackSnd (constantCoeff : K⟦X⟧ →+* K)) := rfl
  rw [hbot, Ideal.mem_bot] at hmem
  exact X_ne_zero (congrArg (fun w ↦ w.1.1) hmem)

/-- In `K⟦X⟧ ×_K K⟦X⟧`, the sum of the two projection kernels equals the maximal ideal. -/
theorem ker_pullbackFst_sup_ker_pullbackSnd_constantCoeff (K : Type u) [Field K] :
    RingHom.ker ((constantCoeff : K⟦X⟧ →+* K).pullbackFst (constantCoeff : K⟦X⟧ →+* K)) ⊔
      RingHom.ker ((constantCoeff : K⟦X⟧ →+* K).pullbackSnd (constantCoeff : K⟦X⟧ →+* K)) =
    IsLocalRing.maximalIdeal
      ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) := by
  have : IsLocalHom (constantCoeff : K⟦X⟧ →+* K) :=
    IsLocalHom.of_surjective _ constantCoeff_surjective
  rw [← RingHom.ker_comp_pullbackFst_eq_sup]
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.pullbackFst_apply_coe,
    RingHom.mem_maximalIdeal_pullback_iff_fst, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

/-- Over any field `K`, `K⟦X⟧ ×_K K⟦X⟧` is not an integral domain (`(X, 0) * (0, X) = 0`). -/
theorem not_isDomain_pullback_constantCoeff (K : Type u) [Field K] :
    ¬ IsDomain ((constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K)) := by
  intro hdom
  let a : (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K) :=
    ⟨(X, 0), by change constantCoeff (X : K⟦X⟧) = constantCoeff (0 : K⟦X⟧); simp⟩
  let b : (constantCoeff : K⟦X⟧ →+* K).pullback (constantCoeff : K⟦X⟧ →+* K) :=
    ⟨(0, X), by change constantCoeff (0 : K⟦X⟧) = constantCoeff (X : K⟦X⟧); simp⟩
  rcases mul_eq_zero.mp (Subtype.ext (Prod.ext (mul_zero _) (zero_mul _)) : a * b = 0) with h | h
  · exact X_ne_zero (congrArg (fun w ↦ w.1.1) h)
  · exact X_ne_zero (congrArg (fun w ↦ w.1.2) h)

/-- **Concrete witness over `ℚ`**: `ℚ⟦X⟧ ×_ℚ ℚ⟦X⟧` is a 1-dimensional, Cohen–Macaulay,
Noetherian, non-domain local ring with nonzero projection kernels whose sum is the maximal ideal
and whose vanishing loci meet precisely at the unique closed point. -/
theorem pullback_constantCoeff_rat_witness :
    IsLocalRing ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ∧
      IsNoetherianRing ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ∧
      ringKrullDim ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) = 1 ∧
      IsLocalRing.depth
        (ModuleCat.of ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ))
          ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ))) = 1 ∧
      Module.IsCohenMacaulay
        ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ))
        ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ∧
      TauCeti.Ring.IsCohenMacaulay
        ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ∧
      RingHom.ker ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackFst (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ≠ ⊥ ∧
      RingHom.ker ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackSnd (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ≠ ⊥ ∧
      RingHom.ker ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackFst (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ⊔
        RingHom.ker ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackSnd (constantCoeff : ℚ⟦X⟧ →+* ℚ)) =
        IsLocalRing.maximalIdeal
          ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) ∧
      PrimeSpectrum.zeroLocus (RingHom.ker
          ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackFst (constantCoeff : ℚ⟦X⟧ →+* ℚ)) : Set _) ∩
        PrimeSpectrum.zeroLocus (RingHom.ker
          ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullbackSnd (constantCoeff : ℚ⟦X⟧ →+* ℚ)) : Set _) =
        {IsLocalRing.closedPoint
          ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ))} ∧
      ¬ IsDomain ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (constantCoeff : ℚ⟦X⟧ →+* ℚ)) :=
  ⟨inferInstance, isNoetherianRing_pullback_constantCoeff ℚ,
    ringKrullDim_pullback_constantCoeff ℚ, depth_pullback_constantCoeff ℚ,
    isCohenMacaulay_self_pullback_constantCoeff ℚ, isCohenMacaulay_pullback_constantCoeff ℚ,
    ker_pullbackFst_constantCoeff_ne_bot ℚ, ker_pullbackSnd_constantCoeff_ne_bot ℚ,
    ker_pullbackFst_sup_ker_pullbackSnd_constantCoeff ℚ,
    (constantCoeff : ℚ⟦X⟧ →+* ℚ).zeroLocus_ker_pullbackFst_inter_ker_pullbackSnd _
      constantCoeff_surjective constantCoeff_surjective,
    not_isDomain_pullback_constantCoeff ℚ⟩

/-! #### Sharpness witness: dropping `1 ≤ depth S` loses Cohen–Macaulayness -/

private lemma dualNumber_fstHom_surjective (K : Type u) [CommSemiring K] :
    Function.Surjective (TrivSqZeroExt.fstHom K K K : K[ε] →+* K) := fun c ↦
  ⟨TrivSqZeroExt.inl c, TrivSqZeroExt.fst_inl (M := K) c⟩

/-- For any field `K`, `K⟦X⟧ ×_K K[ε]` is a local ring. -/
instance instIsLocalRingPullbackDualNumber (K : Type u) [Field K] :
    IsLocalRing ((constantCoeff : K⟦X⟧ →+* K).pullback
      (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)) :=
  (constantCoeff : K⟦X⟧ →+* K).isLocalRing_pullback_of_surjective _
    (dualNumber_fstHom_surjective K)

/-- **Krull dimension of the sharpness witness `K⟦X⟧ ×_K K[ε]`**: gluing the 1-dimensional DVR
`K⟦X⟧` to the 0-dimensional Artinian local ring `K[ε]` over `K` gives a 1-dimensional local ring. -/
theorem ringKrullDim_pullback_dualNumber (K : Type u) [Field K] :
    ringKrullDim ((constantCoeff : K⟦X⟧ →+* K).pullback
      (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)) = 1 := by
  have hdim : ringKrullDim K[ε] = 0 := le_antisymm
    (Ring.krullDimLE_iff.mp (.mk₀ fun p hp ↦ IsArtinianRing.isMaximal_of_isPrime p))
    ringKrullDim_nonneg_of_nontrivial
  rw [(constantCoeff : K⟦X⟧ →+* K).ringKrullDim_pullback_eq_max _
    constantCoeff_surjective (dualNumber_fstHom_surjective K),
    IsDiscreteValuationRing.ringKrullDim_eq_one K⟦X⟧, hdim]
  simp

/-- **Zero depth of the sharpness witness `K⟦X⟧ ×_K K[ε]`**: the nonzero element `(0, ε)` is
annihilated by the entire maximal ideal, so `depth (K⟦X⟧ ×_K K[ε]) = 0`. -/
theorem depth_pullback_dualNumber (K : Type u) [Field K] :
    IsLocalRing.depth
      (ModuleCat.of ((constantCoeff : K⟦X⟧ →+* K).pullback
          (TrivSqZeroExt.fstHom K K K : K[ε] →+* K))
        ((constantCoeff : K⟦X⟧ →+* K).pullback
          (TrivSqZeroExt.fstHom K K K : K[ε] →+* K))) = 0 := by
  set g : K[ε] →+* K := (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)
  have : IsLocalHom g := IsLocalHom.of_surjective g (dualNumber_fstHom_surjective K)
  have : IsNoetherianRing ((constantCoeff : K⟦X⟧ →+* K).pullback g) :=
    ((constantCoeff : K⟦X⟧ →+* K).isNoetherianRing_pullback_iff g
      constantCoeff_surjective (dualNumber_fstHom_surjective K)).mpr ⟨inferInstance, inferInstance⟩
  by_contra hne
  have hpos : (1 : ℕ∞) ≤ IsLocalRing.depth
      (ModuleCat.of ((constantCoeff : K⟦X⟧ →+* K).pullback g)
        ((constantCoeff : K⟦X⟧ →+* K).pullback g)) :=
    Order.one_le_iff_ne_zero.mpr hne
  obtain ⟨rs, hlen, hmem, hreg⟩ := IsLocalRing.exists_isWeaklyRegular_of_le_depth
    (ModuleCat.of ((constantCoeff : K⟦X⟧ →+* K).pullback g)
      ((constantCoeff : K⟦X⟧ →+* K).pullback g)) (n := 1) hpos
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
  have ht_mem : t ∈ IsLocalRing.maximalIdeal _ := hmem t (List.mem_singleton_self t)
  have ht_reg : IsSMulRegular _ t :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ t).mp hreg
  have ht_fst0 : constantCoeff t.1.1 = 0 := by
    rw [RingHom.mem_maximalIdeal_pullback_iff_fst, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at ht_mem
    exact ht_mem
  have ht_snd0 : t.1.2.fst = 0 := by
    have hcomm : constantCoeff t.1.1 = t.1.2.fst := t.2
    rw [← hcomm, ht_fst0]
  let ε₀ : (constantCoeff : K⟦X⟧ →+* K).pullback g :=
    ⟨(0, TrivSqZeroExt.inr 1), by
      change constantCoeff (0 : K⟦X⟧) = (TrivSqZeroExt.inr (1 : K) : K[ε]).fst; simp⟩
  have hmul : t * ε₀ = t * 0 := by
    rw [mul_zero]
    refine Subtype.ext (Prod.ext (mul_zero _) ?_)
    exact TrivSqZeroExt.ext (by simp [ht_snd0, ε₀]) (by simp [ht_snd0, ε₀])
  exact one_ne_zero (congrArg (fun w ↦ w.1.2.snd) (ht_reg hmul))

/-- Over any field `K`, `K⟦X⟧ ×_K K[ε]` is not Cohen–Macaulay as a module over itself
(`depth = 0 ≠ 1 = dim`). -/
theorem not_isCohenMacaulay_self_pullback_dualNumber (K : Type u) [Field K] :
    ¬ Module.IsCohenMacaulay
      ((constantCoeff : K⟦X⟧ →+* K).pullback (TrivSqZeroExt.fstHom K K K : K[ε] →+* K))
      ((constantCoeff : K⟦X⟧ →+* K).pullback (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)) := by
  intro hcm
  have h := hcm.depth_eq
  rw [depth_pullback_dualNumber K, Module.supportDim_self_eq_ringKrullDim,
    ringKrullDim_pullback_dualNumber K] at h
  norm_cast at h

/-- Over any field `K`, `K⟦X⟧ ×_K K[ε]` is not a Cohen–Macaulay ring, witnessing sharpness of the
`1 ≤ depth S` hypothesis in `RingHom.isCohenMacaulay_pullback`. -/
theorem not_isCohenMacaulay_pullback_dualNumber (K : Type u) [Field K] :
    ¬ TauCeti.Ring.IsCohenMacaulay
      ((constantCoeff : K⟦X⟧ →+* K).pullback (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)) := by
  have : IsNoetherianRing
      ((constantCoeff : K⟦X⟧ →+* K).pullback (TrivSqZeroExt.fstHom K K K : K[ε] →+* K)) :=
    ((constantCoeff : K⟦X⟧ →+* K).isNoetherianRing_pullback_iff _
      constantCoeff_surjective (dualNumber_fstHom_surjective K)).mpr ⟨inferInstance, inferInstance⟩
  rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing]
  exact not_isCohenMacaulay_self_pullback_dualNumber K

/-- Concrete sharpness witness over `ℚ`: `ℚ⟦X⟧ ×_ℚ ℚ[ε]` is not Cohen–Macaulay. -/
theorem not_isCohenMacaulay_pullback_dualNumber_rat :
    ¬ TauCeti.Ring.IsCohenMacaulay
      ((constantCoeff : ℚ⟦X⟧ →+* ℚ).pullback (TrivSqZeroExt.fstHom ℚ ℚ ℚ : ℚ[ε] →+* ℚ)) :=
  not_isCohenMacaulay_pullback_dualNumber ℚ

end Witness

end PowerSeries
