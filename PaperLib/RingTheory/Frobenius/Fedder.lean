module

public import PaperLib.RingTheory.Frobenius.Purity
public import TauCeti.RingTheory.MvPolynomial.Cartier
public import TauCeti.RingTheory.MvPolynomial.Ideal

import PaperLib.RingTheory.Flat.IdealIntersection
import PaperLib.RingTheory.Frobenius.Kunz.Regularity
import PaperLib.RingTheory.FrobeniusSplitting.CuspidalCompletion
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Cartier Trace–Colon Duality, Fedder's Criterion, and Coordinate-Axes Colength

This module establishes Cartier trace–colon duality over `p`-perfect base rings, Fedder's criterion
for Frobenius splitting and $F$-purity of localized polynomial quotients `(k[X_i]_𝔪) ⧸ I` over a
perfect field `k` of characteristic `p`, the hypersurface specialization, and `[Nontrivial]`
coordinate-axes (`LocalCoordinateAxes p`) vs. plane-cusp (`LocalPlaneCusp p`) witnesses in every
prime characteristic `p`, including the non-flatness of Frobenius and exact Frobenius colength
`2 * p - 1 ≠ p` on the $F$-pure non-regular local ring `LocalCoordinateAxes p`.

## Main declarations

- `Localization.AtPrime.instCharP`,
  `MvPolynomial.mem_frobeniusBracketPow_one_iff_forall_frobeniusTrace`,
  `MvPolynomial.mem_colon_frobeniusBracketPow_one_iff`,
  `MvPolynomial.mem_idealOfVars_frobeniusBracketPow_one_iff`.
- `MvPolynomial.tfae_fedder_criterion`,
  `MvPolynomial.isFPure_quotient_localization_idealOfVars_iff`,
  `MvPolynomial.isRingFrobeniusSplit_quotient_localization_idealOfVars_iff`,
  `MvPolynomial.isFPure_quotient_span_localization_idealOfVars_iff`,
  `MvPolynomial.isRingFrobeniusSplit_quotient_span_localization_idealOfVars_iff`.
- `MvPolynomial.LocalCoordinateAxes`, `MvPolynomial.instNontrivialLocalCoordinateAxes`,
  `MvPolynomial.instIsLocalRingLocalCoordinateAxes`,
  `MvPolynomial.instIsNoetherianRingLocalCoordinateAxes`,
  `MvPolynomial.isCyclicallyFPure_localCoordinateAxes`,
  `MvPolynomial.isReduced_localCoordinateAxes`,
  `MvPolynomial.not_flat_frobenius_localCoordinateAxes`,
  `MvPolynomial.length_quotient_maximalIdeal_map_frobenius_localCoordinateAxes`,
  `MvPolynomial.length_quotient_maximalIdeal_map_frobenius_localCoordinateAxes_ne`.
- `MvPolynomial.LocalPlaneCusp`, `MvPolynomial.isDomain_localPlaneCusp`,
  `MvPolynomial.not_isFPure_localPlaneCusp`, `MvPolynomial.not_isCyclicallyFPure_planeCusp`,
  `MvPolynomial.not_isCyclicallyFPure_localPlaneCusp`.
-/
public section

open scoped nonZeroDivisors

/-! ### 1. Cartier trace–colon duality and Fedder's criterion -/

namespace Localization.AtPrime

/-- Localizing a `[CharP R p]` commutative ring at any prime ideal preserves characteristic `p`. -/
instance instCharP {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (Q : Ideal R) [Q.IsPrime] : CharP (Localization.AtPrime Q) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (algebraMap R (Localization.AtPrime Q)), CharP.cast_eq_zero, map_zero])

end Localization.AtPrime

namespace MvPolynomial

section CartierTraceColonDuality

variable {k σ : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ]

/-- **Cartier trace test for `I^[p]`**: `z ∈ I^[p]` iff `∀ g, frobeniusTrace σ k p (z * g) ∈ I`. -/
theorem mem_frobeniusBracketPow_one_iff_forall_frobeniusTrace (I : Ideal (MvPolynomial σ k))
    (z : MvPolynomial σ k) :
    z ∈ I.frobeniusBracketPow p 1 ↔ ∀ g : MvPolynomial σ k, frobeniusTrace σ k p (z * g) ∈ I := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rw [Ideal.frobeniusBracketPow_def, iterateFrobenius_one] at hz
    induction hz using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨y, hy, rfl⟩; intro g; rw [frobenius_def, frobeniusTrace_pow_mul]
      exact I.mul_mem_right _ hy
    | zero => intro _; simp
    | add _ _ _ _ ihu ihv => intro g; rw [add_mul, map_add]; exact add_mem (ihu g) (ihv g)
    | smul r u _ ihu => intro g; rw [smul_eq_mul, mul_assoc, mul_left_comm r u g]; exact ihu (r * g)
  · classical
    have := Fintype.ofFinite σ; have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : ExpChar k p := .prime Fact.out
    rw [sum_pow_inverseCartier (p := p) z]; refine Submodule.sum_mem _ fun β _ ↦ ?_
    rw [inverseCartier_eq_frobeniusTrace_mul]
    refine Ideal.mul_mem_right _ _ ?_; rw [Ideal.frobeniusBracketPow_def, iterateFrobenius_one]
    exact Ideal.mem_map_of_mem (frobenius (MvPolynomial σ k) p) (by simpa only [mul_comm] using h _)

/-- **Cartier trace–colon duality**: `h ∈ (I^[p] : I)` ↔ `frobeniusTrace` maps `h * I` to `I`. -/
theorem mem_colon_frobeniusBracketPow_one_iff (I : Ideal (MvPolynomial σ k))
    (h : MvPolynomial σ k) :
    h ∈ (I.frobeniusBracketPow p 1).colon (I : Set (MvPolynomial σ k)) ↔
      ∀ f ∈ I, frobeniusTrace σ k p (h * f) ∈ I := by
  refine ⟨fun hh f hf ↦ ?_, fun hh ↦ Submodule.mem_colon.mpr fun f hf ↦ ?_⟩
  · have hfh : f * h ∈ I.frobeniusBracketPow p 1 := by
      simpa only [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp hh f hf
    simpa only [mul_one, mul_comm f h] using
      (mem_frobeniusBracketPow_one_iff_forall_frobeniusTrace I (f * h)).mp hfh 1
  · rw [smul_eq_mul, mem_frobeniusBracketPow_one_iff_forall_frobeniusTrace]
    intro g; rw [mul_assoc]; exact hh (f * g) (I.mul_mem_right g hf)

/-- **Cartier trace test for `𝔪^[p]`**: `h ∈ 𝔪^[p] ↔ ∀ g, frobeniusTrace σ k p (h * g) ∈ 𝔪`. -/
theorem mem_idealOfVars_frobeniusBracketPow_one_iff (h : MvPolynomial σ k) :
    h ∈ (idealOfVars σ k).frobeniusBracketPow p 1 ↔
      ∀ g : MvPolynomial σ k, frobeniusTrace σ k p (h * g) ∈ idealOfVars σ k :=
  mem_frobeniusBracketPow_one_iff_forall_frobeniusTrace (idealOfVars σ k) h

end CartierTraceColonDuality

private abbrev OriginLoc (σ k : Type*) [Field k] := Localization.AtPrime (idealOfVars σ k)

private noncomputable abbrev originAlg (σ k : Type*) [Field k] :=
  algebraMap (MvPolynomial σ k) (OriginLoc σ k)

section FedderPrimaryContraction

variable {k σ : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [Finite σ]

private lemma comap_map_frobeniusBracketPow_idealOfVars :
    (((idealOfVars σ k).frobeniusBracketPow p 1).map (originAlg σ k)).comap (originAlg σ k) =
      (idealOfVars σ k).frobeniusBracketPow p 1 := by
  let 𝔪 := idealOfVars σ k; refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  obtain ⟨u, hu_mem, hu⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl (OriginLoc σ k) _ _).mp hx
  obtain ⟨N, _, hN⟩ := Ideal.exists_pow_le_frobeniusBracketPow 𝔪.fg_of_isNoetherianRing p 1
  have hsup : 𝔪 ⊔ Ideal.span {u} = ⊤ := by
    by_contra hne; have heq := (isMaximal_idealOfVars σ k).eq_of_le hne le_sup_left
    have hu_in : u ∈ 𝔪 ⊔ Ideal.span {u} := Ideal.mem_sup_right (Ideal.subset_span rfl)
    rw [← heq] at hu_in; exact hu_mem hu_in
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp
    (Ideal.isCoprime_iff_sup_eq.mpr (sup_comm 𝔪 _ ▸ hsup)).pow_right
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  exact (calc x = x * (r * u + b) := by rw [hab, mul_one]
    _ = r * (u * x) + x * b := by ring) ▸
    add_mem (Ideal.mul_mem_left _ r hu) (Ideal.mul_mem_left _ x (hN hb))

end FedderPrimaryContraction

section FedderCriterion

variable {k σ : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [Finite σ]

private lemma finitePresentation_frobeniusPushforward_quotient_localization
    (I : Ideal (MvPolynomial σ k)) (hpR : (p : OriginLoc σ k ⧸ I.map (originAlg σ k)) = 0) :
    Module.FinitePresentation (OriginLoc σ k ⧸ I.map (originAlg σ k))
      (Ring.FrobeniusPushforward _ p hpR) := by
  classical
  have := Fintype.ofFinite σ; have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S := OriginLoc σ k; let R := S ⧸ I.map (originAlg σ k)
  let q : S →+* R := Ideal.Quotient.mk (I.map (originAlg σ k)); have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (idealOfVars σ k).primeCompl S inferInstance
  let B := localizationOriginFrobeniusBasis (σ := σ) (k := k) (p := p)
  let eS := PaperLib.toFrobeniusBase S p (localizationOrigin_natCast_eq_zero σ k p)
  let gen : (σ →₀ Fin p) → Ring.FrobeniusPushforward R p hpR := fun β ↦ ⟨q (B β)⟩
  have : Module.Finite R (Ring.FrobeniusPushforward R p hpR) :=
    Module.Finite.of_fg_top ⟨Finset.univ.image gen, eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective x.val
      have hx_eq : x = ∑ β : σ →₀ Fin p, q (eS.symm (B.repr s β)) • gen β := by
        ext
        conv_lhs => rw [← hs, ← B.sum_repr s]
        rw [map_sum]
        change _ = (∑ β : σ →₀ Fin p, q (eS.symm (B.repr s β)) • gen β).val
        rw [show (∑ β : σ →₀ Fin p, q (eS.symm (B.repr s β)) • gen β).val =
          ∑ β : σ →₀ Fin p, (q (eS.symm (B.repr s β)) • gen β).val from
          map_sum (Ring.FrobeniusPushforward.ringEquiv R p hpR).symm _ _]
        exact Finset.sum_congr rfl fun β _ ↦ by
          rw [Algebra.smul_def, PaperLib.algebraMap_frobeniusBase_self, map_mul, map_pow]
          rfl
      rw [hx_eq]; exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (by simp))))⟩
  exact Module.finitePresentation_of_finite R (Ring.FrobeniusPushforward R p hpR)

/-- **Fedder's criterion at the origin**: for every ideal `I`, Frobenius splitting of `S ⧸ I S`,
$F$-purity, `¬ (I^[p] : I) ≤ 𝔪^[p]`, and `¬ ((I S)^[p] : I S) ≤ (𝔪 S)^[p]` are equivalent. -/
theorem tfae_fedder_criterion (I : Ideal (MvPolynomial σ k)) : List.TFAE
    [TauCeti.IsRingFrobeniusSplit (Localization.AtPrime (idealOfVars σ k) ⧸ I.map (algebraMap
    (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p, Ring.IsFPure
    (Localization.AtPrime (idealOfVars σ k) ⧸ I.map (algebraMap (MvPolynomial σ k)
    (Localization.AtPrime (idealOfVars σ k)))) p, ¬ (I.frobeniusBracketPow p 1).colon (I : Set
    (MvPolynomial σ k)) ≤ (idealOfVars σ k).frobeniusBracketPow p 1, ¬ ((I.map (algebraMap
    (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))).frobeniusBracketPow p 1).colon
    (I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k))) : Set
    (Localization.AtPrime (idealOfVars σ k))) ≤ ((idealOfVars σ k).map (algebraMap (MvPolynomial σ
    k) (Localization.AtPrime (idealOfVars σ k)))).frobeniusBracketPow p 1] := by
  let 𝔪 := idealOfVars σ k; let S := OriginLoc σ k; let φ := originAlg σ k
  have hpR : (p : S ⧸ I.map φ) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (I.map φ)) p, CharP.cast_eq_zero, map_zero]
  have := finitePresentation_frobeniusPushforward_quotient_localization I hpR
  have hmap_br : ∀ K : Ideal (MvPolynomial σ k),
      (K.map φ).frobeniusBracketPow p 1 = (K.frobeniusBracketPow p 1).map φ := fun K ↦ by
    rw [Ideal.frobeniusBracketPow_def, Ideal.frobeniusBracketPow_def, Ideal.map_map, Ideal.map_map,
      RingHom.iterateFrobenius_comm]
  have hle_iff : ((I.map φ).frobeniusBracketPow p 1).colon (I.map φ : Set S) ≤
      (𝔪.map φ).frobeniusBracketPow p 1 ↔
      (I.frobeniusBracketPow p 1).colon (I : Set _) ≤ 𝔪.frobeniusBracketPow p 1 := by
    have : Module.Flat (MvPolynomial σ k) S := IsLocalization.flat S 𝔪.primeCompl
    rw [hmap_br I, ← Ideal.map_colon_of_flat (I.frobeniusBracketPow p 1) I.fg_of_isNoetherianRing,
      hmap_br 𝔪, Ideal.map_le_iff_le_comap, comap_map_frobeniusBracketPow_idealOfVars]
  tfae_have 1 ↔ 2 := Ring.isRingFrobeniusSplit_iff_isFPure_of_finitePresentation hpR
  tfae_have 1 ↔ 3 := by
    have hbr (K : Ideal (MvPolynomial σ k)) : K.frobeniusBracketPow p 1 = K.bracketPow p := by
      rw [Ideal.frobeniusBracketPow_def, iterateFrobenius_one,
        Ideal.bracketPow_eq_map_frobenius (CharP.cast_eq_zero _ p)]
    rw [TauCeti.isRingFrobeniusSplit_iff, ← Ring.isFrobeniusSplit_iff, hbr I, hbr 𝔪]
    exact fedder_criterion I
  tfae_have 3 ↔ 4 := not_congr hle_iff.symm
  tfae_finish

/-- **Fedder ($F$-purity)**: for every ideal `I`, `S ⧸ I S` is $F$-pure iff
`¬ (I^[p] : I) ≤ 𝔪^[p]`. -/
theorem isFPure_quotient_localization_idealOfVars_iff (I : Ideal (MvPolynomial σ k)) :
    Ring.IsFPure (Localization.AtPrime (idealOfVars σ k) ⧸ I.map (algebraMap
    (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p ↔ ¬ (I.frobeniusBracketPow p
    1).colon (I : Set (MvPolynomial σ k)) ≤ (idealOfVars σ k).frobeniusBracketPow p 1 :=
  (tfae_fedder_criterion I).out 2 3

/-- **Fedder (splitting)**: for every ideal `I`, `S ⧸ I S` is split iff
`¬ (I^[p] : I) ≤ 𝔪^[p]`. -/
theorem isRingFrobeniusSplit_quotient_localization_idealOfVars_iff (I : Ideal (MvPolynomial σ k)) :
    TauCeti.IsRingFrobeniusSplit (Localization.AtPrime (idealOfVars σ
    k) ⧸ I.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)))) p ↔ ¬
    (I.frobeniusBracketPow p 1).colon (I : Set (MvPolynomial σ k)) ≤ (idealOfVars σ
    k).frobeniusBracketPow p 1 :=
  (tfae_fedder_criterion I).out 1 3

/-- **Hypersurface Fedder**: `S ⧸ (f) S` is $F$-pure iff `f = 0 ∨ f ^ (p - 1) ∉ 𝔪^[p]`. -/
theorem isFPure_quotient_span_localization_idealOfVars_iff (f : MvPolynomial σ k) :
    Ring.IsFPure (Localization.AtPrime (idealOfVars σ k) ⧸ Ideal.span
    {(algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)) f)}) p ↔ f = 0 ∨ f ^
    (p - 1) ∉ (idealOfVars σ k).frobeniusBracketPow p 1 := by
  have hmap : (Ideal.span {f}).map (originAlg σ k) = Ideal.span {(originAlg σ k f)} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hmap, isFPure_quotient_localization_idealOfVars_iff (Ideal.span {f})]
  by_cases hf0 : f = 0
  · subst hf0
    simp only [true_or, iff_true, Ideal.span_singleton_zero, Ideal.bot_frobeniusBracketPow]
    intro hle; have htop : (1 : MvPolynomial σ k) ∈
        (⊥ : Ideal (MvPolynomial σ k)).colon ((⊥ : Ideal (MvPolynomial σ k)) : Set _) :=
      Submodule.mem_colon.mpr fun x hx ↦ by simp [Ideal.mem_bot.mp hx]
    exact (isMaximal_idealOfVars σ k).ne_top ((Ideal.eq_top_iff_one _).mpr
      ((idealOfVars σ k).frobeniusBracketPow_le_self p 1 (hle htop)))
  · simp only [hf0, false_or]
    have hcolon : ((Ideal.span {f}).frobeniusBracketPow p 1).colon (Ideal.span {f} : Set _) =
        Ideal.span {f ^ (p - 1)} := by
      have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
      ext h; rw [Ideal.frobeniusBracketPow_span_singleton, pow_one, Ideal.colon_span,
        Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, ← hp_sub, pow_succ, mul_dvd_mul_iff_right hf0]; simp
    rw [hcolon, Ideal.span_singleton_le_iff_mem]

/-- **Hypersurface Fedder (splitting)**: `S ⧸ (f) S` is split iff `f = 0 ∨ f ^ (p - 1) ∉ 𝔪^[p]`. -/
theorem isRingFrobeniusSplit_quotient_span_localization_idealOfVars_iff (f : MvPolynomial σ k) :
    TauCeti.IsRingFrobeniusSplit (Localization.AtPrime (idealOfVars σ k) ⧸
    Ideal.span {(algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k)) f)}) p ↔ f
    = 0 ∨ f ^ (p - 1) ∉ (idealOfVars σ k).frobeniusBracketPow p 1 := by
  have hmap : (Ideal.span {f}).map (originAlg σ k) = Ideal.span {(originAlg σ k f)} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← isFPure_quotient_span_localization_idealOfVars_iff f, ← hmap]
  exact (tfae_fedder_criterion (Ideal.span {f})).out 1 2
end FedderCriterion
/-! ### 2. Coordinate axes vs. plane cusp witnesses and Frobenius colength -/
section NodeVsCuspWitnesses
/-- `q ∈ (idealOfVars σ R)^[p^e]` iff every `d ∈ q.support` satisfies `p ^ e ≤ d i` for some `i`. -/
theorem mem_frobeniusBracketPow_idealOfVars_iff {R σ : Type*} [CommSemiring R] (p e : ℕ)
    [ExpChar R p] (q : MvPolynomial σ R) : q ∈ (idealOfVars σ R).frobeniusBracketPow p e ↔ ∀ d
    ∈ q.support, ∃ i : σ, p ^ e ≤ d i := by
  have hspan : (idealOfVars σ R).frobeniusBracketPow p e = Ideal.span ((fun s : σ →₀ ℕ ↦
      monomial s (1 : R)) '' Set.range (fun i : σ ↦ Finsupp.single i (p ^ e))) := by
    rw [idealOfVars, Ideal.frobeniusBracketPow_span]; congr 1; ext
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, X_pow_eq_monomial]
  rw [hspan, mem_ideal_span_monomial_image]
  refine forall₂_congr fun d _ ↦ ⟨fun ⟨_, ⟨i, rfl⟩, hle⟩ ↦ ⟨i, by simpa using hle i⟩,
    fun ⟨i, hi⟩ ↦ ⟨Finsupp.single i (p ^ e), ⟨i, rfl⟩, fun j ↦ ?_⟩⟩
  rcases eq_or_ne i j with rfl | hij; · simpa using hi
  simp [hij]
section PrimeWitnesses
variable (p : ℕ) [Fact p.Prime]
private abbrev Poly2 := MvPolynomial (Fin 2) (ZMod p)

private abbrev Loc2 := Localization.AtPrime (idealOfVars (Fin 2) (ZMod p))

/-- Localized coordinate-axes ring `P_𝔪 ⧸ (X 0 * X 1) P_𝔪` over `ZMod p`. -/
abbrev LocalCoordinateAxes : Type := Localization.AtPrime (idealOfVars (Fin 2) (ZMod p)) ⧸
  Ideal.span {(algebraMap (MvPolynomial (Fin 2) (ZMod p))
    (Localization.AtPrime (idealOfVars (Fin 2) (ZMod p))) (X 0 * X 1))}

/-- Localized plane-cusp ring `P_𝔪 ⧸ (X 0 ^ 2 - X 1 ^ 3) P_𝔪` over `ZMod p`. -/
abbrev LocalPlaneCusp : Type := Localization.AtPrime (idealOfVars (Fin 2) (ZMod p)) ⧸
  Ideal.span {(algebraMap (MvPolynomial (Fin 2) (ZMod p))
    (Localization.AtPrime (idealOfVars (Fin 2) (ZMod p))) (X 0 ^ 2 - X 1 ^ 3))}

/-- `(X 0 * X 1) ^ (p - 1) ∉ (idealOfVars (Fin 2) (ZMod p)).frobeniusBracketPow p 1`. -/
theorem mul_X_pow_pred_notMem_frobeniusBracketPow_idealOfVars : ((X 0 * X 1 : MvPolynomial (Fin 2)
    (ZMod p)) ^ (p - 1)) ∉ (idealOfVars (Fin 2) (ZMod p)).frobeniusBracketPow p 1 := by
  rw [mem_frobeniusBracketPow_idealOfVars_iff]; intro hall
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (p - 1) + Finsupp.single 1 (p - 1)
  have hmon : (X 0 * X 1 : Poly2 p) ^ (p - 1) = monomial d 1 := by
    rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hd_supp : d ∈ ((X 0 * X 1 : Poly2 p) ^ (p - 1)).support := by
    rw [hmon, mem_support_iff, coeff_monomial]; simp
  obtain ⟨i, hi⟩ := hall d hd_supp; have := (Fact.out : p.Prime).pos
  fin_cases i <;> (simp only [d, pow_one, Finsupp.coe_add, Pi.add_apply] at hi; simp at hi; omega)

private lemma var_mem_idealOfVars (i : Fin 2) : (X i : Poly2 p) ∈ idealOfVars (Fin 2) (ZMod p) :=
  Ideal.subset_span ⟨i, rfl⟩

private lemma mul_X_mem_idealOfVars : (X 0 * X 1 : Poly2 p) ∈ idealOfVars (Fin 2) (ZMod p) :=
  Ideal.mul_mem_right _ _ (var_mem_idealOfVars p 0)

/-- The localized coordinate axes `LocalCoordinateAxes p` is Frobenius split at `p`. -/
theorem isRingFrobeniusSplit_localCoordinateAxes : TauCeti.IsRingFrobeniusSplit
    (LocalCoordinateAxes p) p :=
  (isRingFrobeniusSplit_quotient_span_localization_idealOfVars_iff (X 0 * X 1 : Poly2 p)).mpr
    (Or.inr (mul_X_pow_pred_notMem_frobeniusBracketPow_idealOfVars p))

/-- The localized coordinate axes `LocalCoordinateAxes p` is $F$-pure at `p`. -/
theorem isFPure_localCoordinateAxes : Ring.IsFPure (LocalCoordinateAxes p) p :=
  (isRingFrobeniusSplit_localCoordinateAxes p).isFPure

/-- The localized coordinate axes `LocalCoordinateAxes p` is not an integral domain. -/
theorem not_isDomain_localCoordinateAxes : ¬ IsDomain (LocalCoordinateAxes p) := by
  let 𝔪 := idealOfVars (Fin 2) (ZMod p); let φ := algebraMap (Poly2 p) (Loc2 p)
  let J := Ideal.span {(φ (X 0 * X 1))}; intro hdom
  have hprod : Ideal.Quotient.mk J (φ (X 0)) * Ideal.Quotient.mk J (φ (X 1)) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hnot : ∀ i j : Fin 2, X i * X j = (X 0 * X 1 : Poly2 p) →
      Ideal.Quotient.mk J (φ (X i)) ≠ 0 := fun i j hij h0 ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem,
      show J = (Ideal.span {X 0 * X 1}).map φ by rw [Ideal.map_span, Set.image_singleton]] at h0
    obtain ⟨u, hu_mem, hu⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl (Loc2 p) _ _).mp h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hu; have hu_eq : u = X j * q :=
      mul_right_cancel₀ (X_ne_zero (R := ZMod p) i) (by rw [← hij] at hq; linear_combination hq)
    exact hu_mem (by
      change u ∈ idealOfVars (Fin 2) (ZMod p)
      rw [← ker_constantCoeff, RingHom.mem_ker, hu_eq, map_mul, constantCoeff_X, zero_mul])
  exact (mul_eq_zero.mp hprod).elim (hnot 0 1 rfl) (hnot 1 0 (mul_comm _ _))

/-- The localized coordinate axes `LocalCoordinateAxes p` is not a regular local ring. -/
theorem not_isRegularLocalRing_localCoordinateAxes :
    ¬ IsRegularLocalRing (LocalCoordinateAxes p) := fun hreg ↦
  not_isDomain_localCoordinateAxes p (@TauCeti.IsRegularLocalRing.isDomain _ _ hreg)

/-- `(X 0 ^ 2 - X 1 ^ 3) ^ (p - 1) ∈ (idealOfVars (Fin 2) (ZMod p)).frobeniusBracketPow p 1`. -/
theorem cusp_pow_pred_mem_frobeniusBracketPow_idealOfVars : ((X 0 ^ 2 - X 1 ^ 3 : MvPolynomial (Fin
    2) (ZMod p)) ^ (p - 1)) ∈ (idealOfVars (Fin 2) (ZMod p)).frobeniusBracketPow p 1 := by
  have hXp : ∀ i : Fin 2, (X i : Poly2 p) ^ p ∈
      (idealOfVars (Fin 2) (ZMod p)).frobeniusBracketPow p 1 := fun i ↦ by
    rw [Ideal.frobeniusBracketPow_def, iterateFrobenius_one]
    exact Ideal.mem_map_of_mem (frobenius (Poly2 p) p) (var_mem_idealOfVars p i)
  rw [sub_eq_add_neg, add_pow]; refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; have := (Fact.out : p.Prime).two_le
  rcases (by omega : p ≤ 2 * k ∨ p ≤ 3 * (p - 1 - k)) with hk0 | hk1
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk0
    rw [show ((X 0 : Poly2 p) ^ 2) ^ k = (X 0 : Poly2 p) ^ p * (X 0 : Poly2 p) ^ r by
      rw [← pow_mul, hr, pow_add], mul_assoc, mul_assoc]
    exact Ideal.mul_mem_right _ _ (hXp 0)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk1
    rw [show (-(X 1 : Poly2 p) ^ 3) ^ (p - 1 - k) =
      (-1 : Poly2 p) ^ (p - 1 - k) * (X 1 : Poly2 p) ^ r * (X 1 : Poly2 p) ^ p by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, hr, pow_add]; ring,
      show ((X 0 : Poly2 p) ^ 2) ^ k *
          ((-1 : Poly2 p) ^ (p - 1 - k) * (X 1 : Poly2 p) ^ r * (X 1 : Poly2 p) ^ p) *
          ↑((p - 1).choose k) =
        (((X 0 : Poly2 p) ^ 2) ^ k * (-1 : Poly2 p) ^ (p - 1 - k) * (X 1 : Poly2 p) ^ r *
          ↑((p - 1).choose k)) * (X 1 : Poly2 p) ^ p by ring]
    exact Ideal.mul_mem_left _ _ (hXp 1)

private lemma isPrime_cusp_ideal : (Ideal.span ({X 0 ^ 2 - X 1 ^ 3} : Set (Poly2 p))).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp
    (MvPolynomial.injective_and_not_flat_frobenius_plane_cusp p).2.1

private lemma cusp_mem_idealOfVars :
    (X 0 ^ 2 - X 1 ^ 3 : Poly2 p) ∈ idealOfVars (Fin 2) (ZMod p) := by
  rw [← ker_constantCoeff, RingHom.mem_ker]; simp

private lemma cusp_ne_zero : (X 0 ^ 2 - X 1 ^ 3 : Poly2 p) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (eval ![(1 : ZMod p), 0]) h0; simp at hev

/-- The localized plane cusp `LocalPlaneCusp p` is an integral domain. -/
theorem isDomain_localPlaneCusp : IsDomain (LocalPlaneCusp p) := by
  let 𝔪 := idealOfVars (Fin 2) (ZMod p); let φ := algebraMap (Poly2 p) (Loc2 p)
  let Q := Ideal.span ({X 0 ^ 2 - X 1 ^ 3} : Set (Poly2 p))
  have hQ_le : Q ≤ 𝔪 := (Ideal.span_singleton_le_iff_mem _).mpr (cusp_mem_idealOfVars p)
  have hdisj : Disjoint (𝔪.primeCompl : Set (Poly2 p)) (Q : Set _) :=
    Set.disjoint_left.mpr fun _ hu hxQ ↦ hu (hQ_le hxQ)
  have hmap : Q.map φ = Ideal.span {(φ (X 0 ^ 2 - X 1 ^ 3))} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr (hmap ▸
    IsLocalization.isPrime_of_isPrime_disjoint 𝔪.primeCompl _ Q (isPrime_cusp_ideal p) hdisj)

/-- The localized plane cusp `LocalPlaneCusp p` is `[Nontrivial]`. -/
theorem nontrivial_localPlaneCusp : Nontrivial (LocalPlaneCusp p) :=
  @IsDomain.toNontrivial _ _ (isDomain_localPlaneCusp p)

/-- The localized plane cusp `LocalPlaneCusp p` is a Noetherian ring. -/
theorem isNoetherianRing_localPlaneCusp : IsNoetherianRing (LocalPlaneCusp p) :=
  have : IsNoetherianRing (Loc2 p) :=
    IsLocalization.isNoetherianRing (idealOfVars (Fin 2) (ZMod p)).primeCompl _ inferInstance
  inferInstance

/-- By Fedder's criterion, `LocalPlaneCusp p` is not $F$-pure at `p`. -/
theorem not_isFPure_localPlaneCusp : ¬ Ring.IsFPure (LocalPlaneCusp p) p := by
  rw [isFPure_quotient_span_localization_idealOfVars_iff (X 0 ^ 2 - X 1 ^ 3 : Poly2 p)]
  exact fun h ↦ h.elim (cusp_ne_zero p)
    (fun hnot ↦ hnot (cusp_pow_pred_mem_frobeniusBracketPow_idealOfVars p))

/-- `LocalPlaneCusp p` is not Frobenius split at `p`. -/
theorem not_isRingFrobeniusSplit_localPlaneCusp :
    ¬ TauCeti.IsRingFrobeniusSplit (LocalPlaneCusp p) p := fun hsplit ↦
  not_isFPure_localPlaneCusp p hsplit.isFPure

/-- `MvPolynomial (Fin 2) (ZMod p) ⧸ (X 0 ^ 2 - X 1 ^ 3)` is not cyclically $F$-pure at `p`. -/
theorem not_isCyclicallyFPure_planeCusp : ¬ Ring.IsCyclicallyFPure (MvPolynomial (Fin 2) (ZMod p) ⧸
    Ideal.span ({X 0 ^ 2 - X 1 ^ 3} : Set (MvPolynomial (Fin 2) (ZMod p)))) p := by
  let swapEquiv := MvPolynomial.renameEquiv (ZMod p) (Equiv.swap (0 : Fin 2) 1)
  have hmap : (Ideal.span ({X 0 ^ 2 - X 1 ^ 3} : Set (Poly2 p))).map swapEquiv.toRingHom =
      cuspidalCubicRelIdeal p := by
    rw [Ideal.map_span, Set.image_singleton, cuspidalCubicRelIdeal_def]
    congr 1; simp [swapEquiv]
  rw [(Ideal.quotientEquiv _ _ swapEquiv.toRingEquiv hmap.symm).isCyclicallyFPure_iff]
  exact CuspidalCubicRing.not_isCyclicallyFPure p

/-- The localized plane cusp `LocalPlaneCusp p` is not cyclically $F$-pure at `p`. -/
theorem not_isCyclicallyFPure_localPlaneCusp : ¬ Ring.IsCyclicallyFPure (LocalPlaneCusp p) p := by
  let swapEquiv := MvPolynomial.renameEquiv (ZMod p) (Equiv.swap (0 : Fin 2) 1)
  let 𝔪 := idealOfVars (Fin 2) (ZMod p)
  have hmem (g : Poly2 p) : swapEquiv g ∈ 𝔪 ↔ g ∈ 𝔪 := by
    change swapEquiv g ∈ idealOfVars (Fin 2) (ZMod p) ↔ g ∈ idealOfVars (Fin 2) (ZMod p)
    rw [← ker_constantCoeff, RingHom.mem_ker, RingHom.mem_ker]
    change constantCoeff (rename (Equiv.swap (0 : Fin 2) 1) g) = 0 ↔ constantCoeff g = 0
    rw [constantCoeff_rename]
  have hmapM : 𝔪.primeCompl.map swapEquiv.toRingEquiv.toMonoidHom = 𝔪.primeCompl := by
    ext f
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    refine ⟨fun ⟨g, hg, hgf⟩ ↦ hgf ▸ fun hf ↦ hg ((hmem g).mp hf), fun hf ↦
      ⟨swapEquiv.symm f, fun h ↦ hf (by
        have h' := (hmem (swapEquiv.symm f)).mpr h
        rwa [swapEquiv.apply_symm_apply] at h'), swapEquiv.apply_symm_apply f⟩⟩
  let eLoc : Loc2 p ≃+* Loc2 p :=
    IsLocalization.ringEquivOfRingEquiv (Loc2 p) (Loc2 p) swapEquiv.toRingEquiv hmapM
  have hmapJ : (Ideal.span {(algebraMap (Poly2 p) (Loc2 p) (X 0 ^ 2 - X 1 ^ 3))}).map
      eLoc.toRingHom =
      (Ideal.span {(X 1 : Poly2 p) ^ 2 - X 0 ^ 3}).map (algebraMap (Poly2 p) (Loc2 p)) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    congr 2
    change eLoc (algebraMap (Poly2 p) (Loc2 p) (X 0 ^ 2 - X 1 ^ 3)) = _
    rw [IsLocalization.ringEquivOfRingEquiv_eq]
    congr 1; simp [swapEquiv]
  rw [(Ideal.quotientEquiv _ _ eLoc hmapJ.symm).isCyclicallyFPure_iff]
  exact not_isCyclicallyFPure_localizationOrigin_cuspidalCubic

/-- `[Nontrivial]` instance on the localized coordinate axes `LocalCoordinateAxes p`. -/
scoped instance instNontrivialLocalCoordinateAxes : Nontrivial (LocalCoordinateAxes p) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Loc2 p)
    (idealOfVars (Fin 2) (ZMod p)) _).mpr (mul_X_mem_idealOfVars p)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hmem))

/-- `IsLocalRing` instance on `LocalCoordinateAxes p`. -/
scoped instance instIsLocalRingLocalCoordinateAxes : IsLocalRing (LocalCoordinateAxes p) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

/-- `IsNoetherianRing` instance on `LocalCoordinateAxes p`. -/
scoped instance instIsNoetherianRingLocalCoordinateAxes :
    IsNoetherianRing (LocalCoordinateAxes p) :=
  have : IsNoetherianRing (Loc2 p) :=
    IsLocalization.isNoetherianRing (idealOfVars (Fin 2) (ZMod p)).primeCompl _ inferInstance
  inferInstance

/-- `CharP (LocalCoordinateAxes p) p` instance in every prime characteristic `p`. -/
scoped instance instCharPLocalCoordinateAxes : CharP (LocalCoordinateAxes p) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero (Loc2 p) p, map_zero]

/-- `ExpChar (LocalCoordinateAxes p) p` instance in every prime characteristic `p`. -/
scoped instance instExpCharLocalCoordinateAxes : ExpChar (LocalCoordinateAxes p) p :=
  .prime Fact.out

/-- The localized coordinate axes `LocalCoordinateAxes p` is cyclically $F$-pure at `p`. -/
theorem isCyclicallyFPure_localCoordinateAxes :
    Ring.IsCyclicallyFPure (LocalCoordinateAxes p) p :=
  @Ring.IsFPure.isCyclicallyFPure (LocalCoordinateAxes p) _ p _ (isFPure_localCoordinateAxes p)

/-- The localized coordinate axes `LocalCoordinateAxes p` is reduced. -/
theorem isReduced_localCoordinateAxes : IsReduced (LocalCoordinateAxes p) :=
  @Ring.IsCyclicallyFPure.isReduced (LocalCoordinateAxes p) _ p _
    (isCyclicallyFPure_localCoordinateAxes p)

/-- Although `LocalCoordinateAxes p` is Frobenius split and $F$-pure at `p`, its Frobenius
endomorphism `frobenius (LocalCoordinateAxes p) p` is not flat. -/
theorem not_flat_frobenius_localCoordinateAxes :
    ¬ (frobenius (LocalCoordinateAxes p) p).Flat := fun hflat ↦
  not_isRegularLocalRing_localCoordinateAxes p
    ((IsLocalRing.isRegularLocalRing_iff_flat_frobenius (R := LocalCoordinateAxes p) p).mpr hflat)

private noncomputable def axesFrobIdeal : Ideal (Poly2 p) :=
  Ideal.span ({X 0 * X 1, X 0 ^ p, X 1 ^ p} : Set (Poly2 p))

private lemma mem_axesFrobIdeal_iff (f : Poly2 p) :
    f ∈ axesFrobIdeal p ↔
      ∀ d ∈ f.support, (1 ≤ d 0 ∧ 1 ≤ d 1) ∨ p ≤ d 0 ∨ p ≤ d 1 := by
  let s : Set (Fin 2 →₀ ℕ) :=
    {Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 0 p, Finsupp.single 1 p}
  have hspan : axesFrobIdeal p = Ideal.span ((fun d ↦ monomial d (1 : ZMod p)) '' s) := by
    rw [axesFrobIdeal]
    congr 1
    have h01 : (X 0 * X 1 : Poly2 p) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [← pow_one (X 0), ← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    simp only [s, Set.image_insert_eq, Set.image_singleton, ← h01, ← X_pow_eq_monomial]
  rw [hspan, mem_ideal_span_monomial_image]
  refine forall₂_congr fun d _ ↦ ⟨fun ⟨si, hsi, hle⟩ ↦ ?_, fun hd ↦ ?_⟩
  · rcases hsi with rfl | rfl | rfl
    · exact Or.inl ⟨by simpa using hle 0, by simpa using hle 1⟩
    · exact Or.inr (Or.inl (by simpa using hle 0))
    · exact Or.inr (Or.inr (by simpa using hle 1))
  · rcases hd with ⟨h0, h1⟩ | h0 | h1
    · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, Or.inl rfl, fun i ↦ ?_⟩
      fin_cases i <;> simpa
    · refine ⟨Finsupp.single 0 p, Or.inr (Or.inl rfl), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0]
    · refine ⟨Finsupp.single 1 p, Or.inr (Or.inr rfl), fun i ↦ ?_⟩
      fin_cases i <;> simp [h1]

private noncomputable def axesCoordMap : Poly2 p →ₗ[ZMod p] (Fin p ⊕ Fin (p - 1) → ZMod p) where
  toFun f := Sum.elim (fun i ↦ f.coeff (Finsupp.single 0 i.1))
    (fun j ↦ f.coeff (Finsupp.single 1 (j.1 + 1)))
  map_add' f g := by ext (_ | _) <;> simp
  map_smul' c f := by ext (_ | _) <;> simp

private lemma ker_axesCoordMap : LinearMap.ker (axesCoordMap p) =
    (axesFrobIdeal p).restrictScalars (ZMod p) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_axesFrobIdeal_iff]
  refine ⟨fun hf d hd ↦ ?_, fun hf ↦ funext fun x ↦ ?_⟩
  · rw [mem_support_iff] at hd
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h01, hd0, hd1⟩
    rcases Nat.eq_zero_or_pos (d 1) with hd1_0 | hd1_pos
    · have hd_eq : d = Finsupp.single 0 (d 0) := by ext k; fin_cases k <;> simp [hd1_0]
      have hc := congr_fun hf (Sum.inl ⟨d 0, hd0⟩)
      simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, ← hd_eq] at hc
      exact hd hc
    · have hd0_0 : d 0 = 0 := by by_contra h0; have := h01 (by omega); omega
      have hd_eq : d = Finsupp.single 1 (d 1 - 1 + 1) := by
        ext k; fin_cases k; · simp [hd0_0]
        · simp [Nat.sub_add_cancel hd1_pos]
      have hc := congr_fun hf (Sum.inr ⟨d 1 - 1, by omega⟩)
      simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, ← hd_eq] at hc
      exact hd hc
  · cases x with
    | inl i =>
      simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply]
      by_contra hne
      have hmem := hf (Finsupp.single 0 i.1) (mem_support_iff.mpr hne)
      have := i.2
      have hs0 : (Finsupp.single (0 : Fin 2) i.1) 0 = i.1 := by simp
      have hs1 : (Finsupp.single (0 : Fin 2) i.1) 1 = 0 := by simp
      rw [hs0, hs1] at hmem; omega
    | inr j =>
      simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply]
      by_contra hne
      have hmem := hf (Finsupp.single 1 (j.1 + 1)) (mem_support_iff.mpr hne)
      have := j.2; have := (Fact.out : p.Prime).pos
      have hs0 : (Finsupp.single (1 : Fin 2) (j.1 + 1)) 0 = 0 := by simp
      have hs1 : (Finsupp.single (1 : Fin 2) (j.1 + 1)) 1 = j.1 + 1 := by simp
      rw [hs0, hs1] at hmem; omega

private lemma surjective_axesCoordMap : Function.Surjective (axesCoordMap p) := fun v ↦ by
  refine ⟨∑ i : Fin p, monomial (Finsupp.single 0 i.1) (v (Sum.inl i)) +
      ∑ j : Fin (p - 1), monomial (Finsupp.single 1 (j.1 + 1)) (v (Sum.inr j)), funext fun x ↦ ?_⟩
  cases x with
  | inl i =>
    simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
    rw [← lcoeff_apply, map_add, map_sum, map_sum]; simp only [lcoeff_apply, coeff_monomial]
    have h1 : ∑ a : Fin p, (if Finsupp.single (0 : Fin 2) a.1 = Finsupp.single 0 i.1
        then v (Sum.inl a) else 0) = v (Sum.inl i) := by
      rw [Finset.sum_eq_single i]; · simp
      · intro a _ ha; rw [ite_eq_right_iff]; intro heq
        exact absurd (Fin.ext (by simpa using Finsupp.ext_iff.mp heq 0)) ha
      · simp
    have h2 : ∑ b : Fin (p - 1), (if Finsupp.single (1 : Fin 2) (b.1 + 1) = Finsupp.single 0 i.1
        then v (Sum.inr b) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        rw [ite_eq_right_iff]; intro heq; have hv := Finsupp.ext_iff.mp heq 1; simp at hv
    rw [h1, h2, add_zero]
  | inr j =>
    simp only [axesCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    rw [← lcoeff_apply, map_add, map_sum, map_sum]; simp only [lcoeff_apply, coeff_monomial]
    have h1 : ∑ a : Fin p, (if Finsupp.single (0 : Fin 2) a.1 = Finsupp.single 1 (j.1 + 1)
        then v (Sum.inl a) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [ite_eq_right_iff]; intro heq; have hv := Finsupp.ext_iff.mp heq 1; simp at hv
    have h2 : ∑ b : Fin (p - 1), (if Finsupp.single (1 : Fin 2) (b.1 + 1) =
        Finsupp.single 1 (j.1 + 1) then v (Sum.inr b) else 0) = v (Sum.inr j) := by
      rw [Finset.sum_eq_single j]; · simp
      · intro b _ hb; rw [ite_eq_right_iff]; intro heq
        have hv : b.1 + 1 = j.1 + 1 := by simpa using Finsupp.ext_iff.mp heq 1
        exact absurd (Fin.ext (by omega)) hb
      · simp
    rw [h1, h2, zero_add]

private lemma length_zmod_quotient_axesFrobIdeal :
    Module.length (ZMod p) (Poly2 p ⧸ axesFrobIdeal p) = ((2 * p - 1 : ℕ) : ℕ∞) := by
  let e : (Poly2 p ⧸ axesFrobIdeal p) ≃ₗ[ZMod p] (Fin p ⊕ Fin (p - 1) → ZMod p) :=
    (Submodule.Quotient.restrictScalarsEquiv (ZMod p) (axesFrobIdeal p)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_axesCoordMap p).symm).trans
        ((axesCoordMap p).quotKerEquivOfSurjective (surjective_axesCoordMap p)))
  rw [e.length_eq, Module.length_eq_finrank, Module.finrank_pi, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  exact congrArg Nat.cast (by omega : p + (p - 1) = 2 * p - 1)

private lemma pow_idealOfVars_le_axesFrobIdeal :
    idealOfVars (Fin 2) (ZMod p) ^ (2 * p) ≤ axesFrobIdeal p := by
  intro f hf; rw [mem_axesFrobIdeal_iff]; intro d hd
  have hdeg : 2 * p ≤ d.degree := by
    by_contra hlt
    exact mem_support_iff.mp hd ((mem_pow_idealOfVars_iff' (2 * p) f).mp hf d (not_le.mp hlt))
  change 2 * p ≤ d.sum fun _ n ↦ n at hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg; omega

private lemma length_self_congr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : A →ₛₗ[e.toRingHom] B :=
    { toFun := e,
      map_add' := e.map_add,
      map_smul' := fun r x ↦ by
        change e (r * x) = e r * e x
        exact e.map_mul r x }
  exact LinearMap.length_eq_of_bijective f e.bijective

/-- **Exact Frobenius colength on the localized coordinate axes**: on the $F$-pure non-regular
1-dimensional local ring `R₁ = LocalCoordinateAxes p`, the Frobenius colength is
`ℓ_{R₁}(R₁ ⧸ 𝔪_{R₁}^[p]) = 2 * p - 1`. -/
theorem length_quotient_maximalIdeal_map_frobenius_localCoordinateAxes :
    Module.length (LocalCoordinateAxes p)
      (LocalCoordinateAxes p ⧸
        (IsLocalRing.maximalIdeal (LocalCoordinateAxes p)).map
          (frobenius (LocalCoordinateAxes p) p)) =
      ((2 * p - 1 : ℕ) : ℕ∞) := by
  let 𝔪 := idealOfVars (Fin 2) (ZMod p); let S := Loc2 p; let φ := algebraMap (Poly2 p) S
  let J : Ideal S := Ideal.span {(φ (X 0 * X 1))}
  let q : S →+* LocalCoordinateAxes p := Ideal.Quotient.mk J
  have hm_quot : IsLocalRing.maximalIdeal (LocalCoordinateAxes p) =
      (IsLocalRing.maximalIdeal S).map q :=
    (IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective).symm
  have hm_frob : (IsLocalRing.maximalIdeal (LocalCoordinateAxes p)).map
      (frobenius (LocalCoordinateAxes p) p) =
      ((𝔪.frobeniusBracketPow p 1).map φ).map q := by
    rw [hm_quot, ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 S, Ideal.map_map, Ideal.map_map,
      Ideal.frobeniusBracketPow_def, iterateFrobenius_one, Ideal.map_map, Ideal.map_map]
    refine congrArg (fun f : Poly2 p →+* LocalCoordinateAxes p ↦ Ideal.map f 𝔪)
      (RingHom.ext fun x ↦ ?_)
    change frobenius (LocalCoordinateAxes p) p (q (φ x)) = q (φ (frobenius (Poly2 p) p x))
    rw [frobenius_def, frobenius_def, map_pow, map_pow]
  have hsup_eq : J ⊔ (𝔪.frobeniusBracketPow p 1).map φ = (axesFrobIdeal p).map φ := by
    have hJ : J = (Ideal.span {X 0 * X 1}).map φ := by rw [Ideal.map_span, Set.image_singleton]
    have hbr : 𝔪.frobeniusBracketPow p 1 = Ideal.span ({X 0 ^ p, X 1 ^ p} : Set (Poly2 p)) := by
      rw [Ideal.frobeniusBracketPow_def, iterateFrobenius_one]
      change (Ideal.span (Set.range (X : Fin 2 → Poly2 p))).map (frobenius (Poly2 p) p) = _
      rw [Ideal.map_span]; congr 1
      have hrng : Set.range (X : Fin 2 → Poly2 p) = {X 0, X 1} := by
        ext g; simp [Fin.exists_fin_two, eq_comm]
      rw [hrng, Set.image_insert_eq, Set.image_singleton, frobenius_def, frobenius_def]
    rw [hJ, hbr, ← Ideal.map_sup]; congr 1; rw [axesFrobIdeal, ← Ideal.span_union,
      Set.singleton_union]
  let e₀ := IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔪 S (2 * p)
  let qR := Ideal.Quotient.mk (𝔪 ^ (2 * p))
  let qS := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S ^ (2 * p))
  have hS_le : IsLocalRing.maximalIdeal S ^ (2 * p) ≤ (axesFrobIdeal p).map φ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 S, ← Ideal.map_pow]
    exact Ideal.map_mono (pow_idealOfVars_le_axesFrobIdeal p)
  have hmap_e₀ : ((axesFrobIdeal p).map qR).map e₀.toRingEquiv.toRingHom =
      ((axesFrobIdeal p).map φ).map qS := by
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (Ideal.map · (axesFrobIdeal p)) (RingHom.ext fun r ↦ e₀.commutes r)
  let e_poly_loc : (Poly2 p ⧸ axesFrobIdeal p) ≃+* (S ⧸ (axesFrobIdeal p).map φ) :=
    ((DoubleQuot.quotQuotEquivQuotOfLE (pow_idealOfVars_le_axesFrobIdeal p)).symm.trans
      (Ideal.quotientEquiv ((axesFrobIdeal p).map qR) (((axesFrobIdeal p).map φ).map qS)
        e₀.toRingEquiv hmap_e₀.symm)).trans
      (DoubleQuot.quotQuotEquivQuotOfLE hS_le)
  let K := (IsLocalRing.maximalIdeal (LocalCoordinateAxes p)).map
    (frobenius (LocalCoordinateAxes p) p)
  let e_quot : (LocalCoordinateAxes p ⧸ K) ≃+* (S ⧸ (axesFrobIdeal p).map φ) :=
    (Ideal.quotEquivOfEq hm_frob).trans
      ((DoubleQuot.quotQuotEquivQuotSup J ((𝔪.frobeniusBracketPow p 1).map φ)).trans
        (Ideal.quotEquivOfEq hsup_eq))
  have hlen_res : Module.length (IsLocalRing.ResidueField (ZMod p))
      (IsLocalRing.ResidueField S) = 1 := by
    have hsurj : Function.Surjective (algebraMap (ZMod p) (IsLocalRing.ResidueField S)) :=
        fun z ↦ by
      obtain ⟨f, rfl⟩ := ((IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 S).surjective.comp
        Ideal.Quotient.mk_surjective) z
      refine ⟨constantCoeff f, ?_⟩
      change _ = IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 S (Ideal.Quotient.mk 𝔪 f)
      have hf : Ideal.Quotient.mk 𝔪 (C (constantCoeff f)) = Ideal.Quotient.mk 𝔪 f := by
        rw [Ideal.Quotient.eq]
        change C (constantCoeff f) - f ∈ idealOfVars (Fin 2) (ZMod p)
        rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
      rw [← hf, IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]; rfl
    exact (LinearEquiv.ofBijective
      (Algebra.linearMap (IsLocalRing.ResidueField (ZMod p)) (IsLocalRing.ResidueField S))
      ⟨RingHom.injective _, fun y ↦ by
        obtain ⟨c, rfl⟩ := hsurj y
        exact ⟨IsLocalRing.residue (ZMod p) c, rfl⟩⟩).symm.length_eq.trans
      (Module.length_eq_one_iff.mpr inferInstance)
  calc Module.length (LocalCoordinateAxes p) (LocalCoordinateAxes p ⧸ K)
      = Module.length (LocalCoordinateAxes p ⧸ K) (LocalCoordinateAxes p ⧸ K) :=
        Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    _ = Module.length (S ⧸ (axesFrobIdeal p).map φ) (S ⧸ (axesFrobIdeal p).map φ) :=
        length_self_congr e_quot
    _ = Module.length S (S ⧸ (axesFrobIdeal p).map φ) :=
        (Module.length_eq_of_surjective Ideal.Quotient.mk_surjective).symm
    _ = Module.length (ZMod p) (S ⧸ (axesFrobIdeal p).map φ) := by
        have h := IsLocalRing.length_restrictScalars (ZMod p) S (S ⧸ (axesFrobIdeal p).map φ)
        rw [hlen_res, mul_one] at h; exact h.symm
    _ = Module.length (ZMod p) (Poly2 p ⧸ axesFrobIdeal p) := by
        have he_lin : ∀ (c : ZMod p) (x : Poly2 p ⧸ axesFrobIdeal p),
            e_poly_loc (c • x) = c • e_poly_loc x := fun c x ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← ZMod.natCast_zmod_val c,
            map_natCast (algebraMap (ZMod p) _), map_natCast (algebraMap (ZMod p) _), map_natCast]
        exact (LinearEquiv.ofBijective
          { toFun := e_poly_loc, map_add' := e_poly_loc.map_add, map_smul' := he_lin }
          e_poly_loc.bijective).symm.length_eq
    _ = ((2 * p - 1 : ℕ) : ℕ∞) := length_zmod_quotient_axesFrobIdeal p

/-- On `R₁ = LocalCoordinateAxes p`, the Frobenius colength `ℓ_{R₁}(R₁ ⧸ 𝔪_{R₁}^[p]) = 2 * p - 1`
differs strictly from the regular-ring value `p ^ 1 = p`. -/
theorem length_quotient_maximalIdeal_map_frobenius_localCoordinateAxes_ne :
    Module.length (LocalCoordinateAxes p)
      (LocalCoordinateAxes p ⧸
        (IsLocalRing.maximalIdeal (LocalCoordinateAxes p)).map
          (frobenius (LocalCoordinateAxes p) p)) ≠
      (p : ℕ∞) := by
  rw [length_quotient_maximalIdeal_map_frobenius_localCoordinateAxes p, ne_eq, Nat.cast_inj]
  have := (Fact.out : p.Prime).two_le
  omega

end PrimeWitnesses
end NodeVsCuspWitnesses
end MvPolynomial
end
