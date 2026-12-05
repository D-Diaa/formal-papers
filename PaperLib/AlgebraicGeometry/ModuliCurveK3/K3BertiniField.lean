/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Valuation.LocalSubring
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Algebraic Bertini Irreducibility via Hurwitz and Zariski's Lemma

For a monic irreducible polynomial `P(X, Y, Z) ∈ k[X, Y][Z]` of `Z`-degree `d ≥ 1` over an
algebraically closed field `k` of characteristic zero, there exists a nonzero polynomial
`G(a, b) ∈ k[a, b]` such that whenever `G(a, b) ≠ 0`, the affine hyperplane slice
`P(X, a X + b, Z) ∈ k[X][Z]` is irreducible.

The proof has four modular steps:
1. `isIntegrallyClosedIn_ratFunc`: `k(T)` is algebraically closed in `K(T)` whenever `k` is
   algebraically closed.
2. `hurwitz_finrank_eq_one_of_unramified_finite`: a finite extension `L / k(u)` in characteristic
   zero with `k` algebraically closed in `L` that is unramified at all finite places of `k(u)`
   has degree `1`.
3. `isIntegrallyClosedIn_shearSubfield`: for a finite extension `K / k(x, y)`, the shear subfield
   `k(T, y - T x)` is algebraically closed in `K(T)`.
4. `exists_poly_irreducible_slice`: combining (3) with weighted-degree bounds and Zariski's lemma
   produces `G(a, b) ≠ 0` certifying irreducibility of `P(X, a X + b, Z)`.
-/

public section

open Polynomial MvPolynomial CategoryTheory
open TauCeti

namespace AlgebraicGeometry.K3Projective

noncomputable section

/-! ### 1. Constant-field algebraic closure in rational function extensions `K(T) / k(T)` -/

section RatFuncConstantClosure

/-- Natural field embedding `k(T) →+* K(T)` induced by an algebra `k → K`. -/
def ratFuncMapHom (k K : Type*) [Field k] [Field K] [Algebra k K] :
    RatFunc k →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k K))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k K).injective))

lemma ratFuncMapHom_algebraMap (k K : Type*) [Field k] [Field K] [Algebra k K] (p : k[X]) :
    ratFuncMapHom k K (algebraMap k[X] (RatFunc k) p) =
      algebraMap K[X] (RatFunc K) (p.map (algebraMap k K)) := by
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k K))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k K).injective)) p 1
  simpa [ratFuncMapHom, RatFunc.coe_mapRingHom_eq_coe_map] using h

@[simp]
lemma ratFuncMapHom_C (k K : Type*) [Field k] [Field K] [Algebra k K] (c : k) :
    ratFuncMapHom k K (RatFunc.C c) = RatFunc.C (algebraMap k K c) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ratFuncMapHom_algebraMap,
    Polynomial.map_C]

@[simp]
lemma ratFuncMapHom_X (k K : Type*) [Field k] [Field K] [Algebra k K] :
    ratFuncMapHom k K RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X, ratFuncMapHom_algebraMap,
    Polynomial.map_X]

/-- If `k` is algebraically closed and `f ∈ K(T)` is algebraic over `k(T)`, then `f ∈ k(T)`.
Proof: writing `f = p / q` with `gcd(p, q) = 1` and `q` monic, every root `α ∈ K̄` of `q` or `p`
is algebraic over `k` because `P(T, f) = 0` forces `P_d(α) = 0` or `P_0(α) = 0`, so all roots lie
in `k` and the leading coefficient of `p` satisfies a polynomial over `k`. -/
theorem mem_range_ratFuncMapHom_of_isIntegral {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {f : RatFunc K}
    (hf : ∃ Q : (RatFunc k)[X], Q ≠ 0 ∧ Q.eval₂ (ratFuncMapHom k K) f = 0) :
    f ∈ Set.range (ratFuncMapHom k K) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, map_zero _⟩
  -- Clear T-denominators in `Q ∈ k(T)[U]` to get a nonzero `R ∈ k[T][U]` with `R(f) = 0`.
  obtain ⟨Q, hQ0, hQf⟩ := hf
  let R : k[X][X] := IsLocalization.integerNormalization (nonZeroDivisors k[X]) Q
  have hR0 : R ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) Q
    have : (c : k[X]) • Q = 0 := by dsimp only [R] at h0; rw [← hc, h0, Polynomial.map_zero]
    have hcz : algebraMap k[X] (RatFunc k) c ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero hc0
        (IsFractionRing.injective k[X] (RatFunc k) (h.trans (map_zero _).symm))
    rw [Algebra.smul_def] at this
    exact hQ0 ((mul_eq_zero.mp this).resolve_left (Polynomial.C_ne_zero.mpr hcz))
  have hRf : R.eval₂ ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K)))
      f = 0 := by
    obtain ⟨c, _, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) Q
    have hmap : R.map (algebraMap k[X] (RatFunc k)) =
        Polynomial.C (algebraMap k[X] (RatFunc k) c) * Q := by
      simpa [R, Algebra.smul_def] using hc
    have hcomp : (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K)) =
        (ratFuncMapHom k K).comp (algebraMap k[X] (RatFunc k)) := by
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
      exact (ratFuncMapHom_algebraMap k K p).symm
    rw [hcomp, ← Polynomial.eval₂_map, hmap, Polynomial.eval₂_mul, Polynomial.eval₂_C, hQf,
      mul_zero]
  -- Reduce `R` modulo powers of `X` so `R.coeff 0 ≠ 0`.
  have hex : ∃ n : ℕ, ∃ R' : k[X][X], R' ≠ 0 ∧ R'.coeff 0 ≠ 0 ∧
      R'.eval₂ ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K)))
        f = 0 := by
    set m : ℕ := R.rootMultiplicity 0
    have hdvd : Polynomial.X ^ m ∣ R := by simpa [m] using pow_rootMultiplicity_dvd R 0
    obtain ⟨g, hg⟩ := hdvd
    have hq : R /ₘ (Polynomial.X ^ m) = g := by
      rw [hg, Polynomial.mul_divByMonic_cancel_left _ (monic_X_pow m)]
    refine ⟨m, R /ₘ (Polynomial.X ^ m), ?_, ?_, ?_⟩
    · intro h0
      rw [hq] at h0
      exact hR0 (by rw [hg, h0, mul_zero])
    · intro hc0
      have hdiv : Polynomial.X ∣ R /ₘ (Polynomial.X ^ m) :=
        Polynomial.X_dvd_iff.mpr hc0
      rw [hq] at hdiv
      obtain ⟨h, hh⟩ := hdiv
      have hdvd' : Polynomial.X ^ (m + 1) ∣ R := ⟨h, by rw [hg, hh, pow_succ]; ring⟩
      have hle : m + 1 ≤ R.rootMultiplicity 0 :=
        (Polynomial.le_rootMultiplicity_iff hR0).mpr (by simpa using hdvd')
      omega
    · rw [hq]
      rw [hg, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hRf
      exact (mul_eq_zero.mp hRf).resolve_left (pow_ne_zero _ hf0)
  obtain ⟨_, R', hR'0, hR'c0, hR'f⟩ := hex
  -- Write `f = p / q` with `p, q ∈ K[X]`, `IsCoprime p q`, `q.Monic`.
  set p := f.num
  set q := f.denom
  have hq_monic : q.Monic := RatFunc.monic_denom f
  have hq0 : q ≠ 0 := hq_monic.ne_zero
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hf0
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom f
  have hf_eq : f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    (RatFunc.num_div_denom f).symm
  -- Homogenize `R'(p / q) = 0` in `K[X]` by multiplying by `q^n`.
  set n := R'.natDegree
  have hhom : ∑ i ∈ Finset.range (n + 1),
      (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i) = 0 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_zero, map_sum]
    have hqF : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h ↦
      hq0 (IsFractionRing.injective K[X] (RatFunc K) (h.trans (map_zero _).symm))
    have hpow : algebraMap K[X] (RatFunc K) q ^ n ≠ 0 := pow_ne_zero n hqF
    have hmul : algebraMap K[X] (RatFunc K) q ^ n *
        R'.eval₂ ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap k K)))
          f = 0 := by
      rw [hR'f, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, hf_eq, div_pow]
    change algebraMap K[X] (RatFunc K) ((R'.coeff i).map (algebraMap k K)) *
        algebraMap K[X] (RatFunc K) p ^ i * algebraMap K[X] (RatFunc K) q ^ (n - i) =
      algebraMap K[X] (RatFunc K) q ^ n *
        (algebraMap K[X] (RatFunc K) ((R'.coeff i).map (algebraMap k K)) *
          (algebraMap K[X] (RatFunc K) p ^ i / algebraMap K[X] (RatFunc K) q ^ i))
    have hqsplit : algebraMap K[X] (RatFunc K) q ^ n =
        algebraMap K[X] (RatFunc K) q ^ (n - i) * algebraMap K[X] (RatFunc K) q ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hqsplit]
    field_simp [hqF]
  -- Deduce `q ∣ R'.leadingCoeff.map` and `p ∣ (R'.coeff 0).map`.
  have hq_dvd : q ∣ R'.leadingCoeff.map (algebraMap k K) := by
    have h1 : q ∣ R'.leadingCoeff.map (algebraMap k K) * p ^ n := by
      have hsplit : ∑ i ∈ Finset.range (n + 1),
          (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i) =
          (∑ i ∈ Finset.range n,
            (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i)) +
          R'.leadingCoeff.map (algebraMap k K) * p ^ n := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
      have hsum_dvd : q ∣ ∑ i ∈ Finset.range n,
          (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i) := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hpos : 1 ≤ n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
        exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
      have hneg : R'.leadingCoeff.map (algebraMap k K) * p ^ n =
          -(∑ i ∈ Finset.range n,
            (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i)) := by
        rw [hsplit] at hhom
        exact eq_neg_of_add_eq_zero_right hhom
      rw [hneg]
      exact hsum_dvd.neg_right
    exact (hcop.symm.pow_right (n := n)).dvd_of_dvd_mul_right h1
  have hp_dvd : p ∣ (R'.coeff 0).map (algebraMap k K) := by
    have h1 : p ∣ (R'.coeff 0).map (algebraMap k K) * q ^ n := by
      have hsplit : ∑ i ∈ Finset.range (n + 1),
          (R'.coeff i).map (algebraMap k K) * p ^ i * q ^ (n - i) =
          (R'.coeff 0).map (algebraMap k K) * q ^ n +
          ∑ i ∈ Finset.range n,
            (R'.coeff (i + 1)).map (algebraMap k K) * p ^ (i + 1) * q ^ (n - (i + 1)) := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, add_comm]
      have hsum_dvd : p ∣ ∑ i ∈ Finset.range n,
          (R'.coeff (i + 1)).map (algebraMap k K) * p ^ (i + 1) * q ^ (n - (i + 1)) := by
        refine Finset.dvd_sum fun i _ ↦ ?_
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
      have hneg : (R'.coeff 0).map (algebraMap k K) * q ^ n =
          -(∑ i ∈ Finset.range n,
            (R'.coeff (i + 1)).map (algebraMap k K) * p ^ (i + 1) * q ^ (n - (i + 1))) := by
        rw [hsplit] at hhom
        exact eq_neg_of_add_eq_zero_left hhom
      rw [hneg]
      exact hsum_dvd.neg_right
    exact (hcop.pow_right (n := n)).dvd_of_dvd_mul_right h1
  -- Over an algebraically closed field `k`, any monic divisor of a nonzero `g.map (algebraMap k K)`
  -- lies in the image of `k[X] → K[X]`.
  have hmem_of_monic_dvd : ∀ {g : k[X]} {h : K[X]}, g ≠ 0 → h.Monic →
      h ∣ g.map (algebraMap k K) → ∃ h₀ : k[X], h₀.map (algebraMap k K) = h := by
    intro g h hg0 hh_monic hdvd
    induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
    | _ m ih =>
      by_cases hm : m = 0
      · have h1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_monic (hn.trans hm)
        exact ⟨1, by rw [Polynomial.map_one, h1]⟩
      · have hpos : 0 < h.natDegree := by omega
        -- `g.map (algebraMap k K)` splits completely over `k` into linear factors `(X - C c)`.
        have hg_splits : g.Splits := IsAlgClosed.splits g
        have hlin : ∃ c : k, (Polynomial.X - Polynomial.C (algebraMap k K c)) ∣ h := by
          obtain ⟨r, hr⟩ := hdvd
          have hne : g.map (algebraMap k K) ≠ 0 := by
            intro h0
            exact hg0 (Polynomial.map_injective _ (algebraMap k K).injective
              (h0.trans (Polynomial.map_zero _).symm))
          have hmem_roots : (h.roots : Multiset K) ⊆ (g.map (algebraMap k K)).roots := by
            intro a ha
            rw [Polynomial.mem_roots hne, Polynomial.IsRoot, hr, Polynomial.eval_mul,
              (Polynomial.mem_roots hh_monic.ne_zero).mp ha, zero_mul]
          have hgK_splits : (g.map (algebraMap k K)).Splits := hg_splits.map (algebraMap k K)
          have hh_splits : h.Splits := hgK_splits.of_dvd hne ⟨r, hr⟩
          have hcard : h.roots.card = h.natDegree := hh_splits.natDegree_eq_card_roots.symm
          have hne_roots : h.roots ≠ 0 := by
            intro h0; rw [h0, Multiset.card_zero] at hcard; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne_roots
          have hroots_map : (g.map (algebraMap k K)).roots = g.roots.map (algebraMap k K) :=
            hg_splits.roots_map (algebraMap k K)
          have ha_mem : a ∈ g.roots.map (algebraMap k K) := hroots_map ▸ hmem_roots ha
          obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha_mem
          exact ⟨c, Polynomial.dvd_iff_isRoot.mpr
            ((Polynomial.mem_roots hh_monic.ne_zero).mp ha)⟩
        obtain ⟨c, h', hh'⟩ := hlin
        have hlin_monic : (Polynomial.X - Polynomial.C (algebraMap k K c)).Monic :=
          Polynomial.monic_X_sub_C _
        have hh'_monic : h'.Monic := by
          have := hh_monic
          rw [hh'] at this
          exact Polynomial.Monic.of_mul_monic_left hlin_monic this
        have hh'_deg : h'.natDegree < m := by
          have hdeg : h.natDegree =
              (Polynomial.X - Polynomial.C (algebraMap k K c)).natDegree + h'.natDegree := by
            rw [hh', Polynomial.natDegree_mul hlin_monic.ne_zero hh'_monic.ne_zero]
          rw [Polynomial.natDegree_X_sub_C] at hdeg
          omega
        obtain ⟨h₀', hh₀'⟩ := ih h'.natDegree hh'_deg hh'_monic
          (dvd_trans ⟨Polynomial.X - Polynomial.C (algebraMap k K c), by rw [hh', mul_comm]⟩ hdvd)
          rfl
        refine ⟨(Polynomial.X - Polynomial.C c) * h₀', ?_⟩
        rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hh₀', hh']
  obtain ⟨q₀, hq₀⟩ := hmem_of_monic_dvd
    (Polynomial.leadingCoeff_ne_zero.mpr hR'0) hq_monic hq_dvd
  -- Normalize `p = C (p.leadingCoeff) * p_monic`.
  let c_p : K := p.leadingCoeff
  have hcp0 : c_p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  let p_monic : K[X] := Polynomial.C c_p⁻¹ * p
  have hpm_monic : p_monic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hcp0]
  have hp_eq : p = Polynomial.C c_p * p_monic := by
    dsimp only [p_monic]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hcp0, Polynomial.C_1, one_mul]
  have hpm_dvd : p_monic ∣ (R'.coeff 0).map (algebraMap k K) := by
    refine dvd_trans ⟨Polynomial.C c_p, ?_⟩ hp_dvd
    rw [hp_eq, mul_comm]
  obtain ⟨p₀, hp₀⟩ := hmem_of_monic_dvd hR'c0 hpm_monic hpm_dvd
  -- Finally, `c_p ∈ K` is algebraic over `k`, hence lies in `k` since `k` is algebraically closed.
  have hcp_mem : ∃ c₀ : k, algebraMap k K c₀ = c_p := by
    let S_poly : k[X][X] := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (R'.coeff i * p₀ ^ i * q₀ ^ (n - i)) * Polynomial.X ^ i
    have hS0 : S_poly ≠ 0 := by
      intro h0
      have hcoeff : S_poly.coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
      have hcn : S_poly.coeff n = R'.leadingCoeff * p₀ ^ n := by
        dsimp only [S_poly]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single n]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
          rfl
        · intro i _ hin; simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hin, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      rw [hcn] at hcoeff
      have hp₀0 : p₀ ≠ 0 := fun h ↦
        hpm_monic.ne_zero (by rw [← hp₀, h, Polynomial.map_zero])
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR'0) (pow_ne_zero n hp₀0) hcoeff
    -- Pick a `T`-degree `j` where some coefficient of `S_poly` has nonzero `T^j`-coefficient.
    have hex_j : ∃ j : ℕ, ∃ i ∈ Finset.range (n + 1),
        (R'.coeff i * p₀ ^ i * q₀ ^ (n - i)).coeff j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS0
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      dsimp only [S_poly]
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      by_cases hi : i ∈ Finset.range (n + 1)
      · rw [Finset.sum_eq_single i]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          exact AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ hall j i hi)
        · intro k _ hki; simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hki, ↓reduceIte]
        · intro hnot; exact absurd hi hnot
      · rw [Finset.sum_eq_zero]
        intro k hk
        have hki : i ≠ k := fun h ↦ hi (h ▸ hk)
        simp only [Polynomial.coeff_C_mul_X_pow, hki, ↓reduceIte]
    obtain ⟨j, i₀, hi₀, hij0⟩ := hex_j
    let g_cp : k[X] := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((R'.coeff i * p₀ ^ i * q₀ ^ (n - i)).coeff j) * Polynomial.X ^ i
    have hg_cp0 : g_cp ≠ 0 := by
      intro h0
      have hc := congrArg (fun u : k[X] ↦ u.coeff i₀) h0
      dsimp only [g_cp] at hc
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      rw [Finset.sum_eq_single i₀] at hc
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
        exact hij0 hc
      · intro k _ hki; simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hki, ↓reduceIte]
      · intro hnot; exact absurd hi₀ hnot
    have hg_eval : Polynomial.aeval c_p g_cp = 0 := by
      dsimp only [g_cp]
      rw [Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom, map_sum]
      have hcoeff_j := congrArg (fun u : K[X] ↦ u.coeff j) hhom
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff_j
      rw [← hcoeff_j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, hp_eq, mul_pow, ← Polynomial.C_pow,
        ← hp₀, ← hq₀]
      have hmul_eq : (R'.coeff i).map (algebraMap k K) *
          (Polynomial.C (c_p ^ i) * p₀.map (algebraMap k K) ^ i) *
          q₀.map (algebraMap k K) ^ (n - i) =
          Polynomial.C (c_p ^ i) * (R'.coeff i * p₀ ^ i * q₀ ^ (n - i)).map (algebraMap k K) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
        ring
      rw [hmul_eq, Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
    -- Since `k` is algebraically closed, `g_cp` splits over `k`, so its root `c_p` lies in `k`.
    have hgs : g_cp.Splits := IsAlgClosed.splits g_cp
    have hrm : (g_cp.map (algebraMap k K)).roots = g_cp.roots.map (algebraMap k K) :=
      hgs.roots_map (algebraMap k K)
    have hgK0 : g_cp.map (algebraMap k K) ≠ 0 := fun h ↦
      hg_cp0 (Polynomial.map_injective _ (algebraMap k K).injective
        (h.trans (Polynomial.map_zero _).symm))
    have hmem : c_p ∈ (g_cp.map (algebraMap k K)).roots := by
      rw [Polynomial.mem_roots hgK0, Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
      exact hg_eval
    rw [hrm] at hmem
    obtain ⟨c₀, _, hc₀⟩ := Multiset.mem_map.mp hmem
    exact ⟨c₀, hc₀⟩
  obtain ⟨c₀, hc₀⟩ := hcp_mem
  refine ⟨algebraMap k[X] (RatFunc k) (Polynomial.C c₀ * p₀) / algebraMap k[X] (RatFunc k) q₀, ?_⟩
  rw [map_div₀, ratFuncMapHom_algebraMap, ratFuncMapHom_algebraMap,
    Polynomial.map_mul, Polynomial.map_C, hc₀, hp₀, hq₀, ← hp_eq, ← hf_eq]

end RatFuncConstantClosure

/-! ### 2. Hurwitz Unramifiedness Criterion over Rational Function Fields -/

section HurwitzCriterion

/-- **Hurwitz unramifiedness criterion in characteristic zero:**
if `L / k(u)` is a finite extension of function fields with `k` algebraically closed in `L` and
`CharZero k`, and every place `w` of `L / k` lying over a finite place of `k(u)` is unramified
(`ramificationIdx (RatFunc k) w = 1`), then `[L : k(u)] = 1`. -/
theorem hurwitz_finrank_eq_one_of_unramified_finite {k L : Type*} [Field k] [CharZero k]
    [Field L] [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L]
    (hkL : IsIntegrallyClosedIn k L)
    (hunram : ∀ w : Place k L, w.restrict k (RatFunc k) ≠ Place.infty k →
      Place.ramificationIdx (RatFunc k) w = 1) :
    Module.finrank (RatFunc k) L = 1 := by
  have hRatF : IsFunctionField k (RatFunc k) := IsFunctionField.ratFunc k
  have _ : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have _ : Algebra.IsSeparable (RatFunc k) L := inferInstance
  -- Every place of `L / k` is tamely ramified in characteristic zero.
  have htame : Divisor.tameDifferent k L hRatF = Divisor.different k L hRatF :=
    (Divisor.tameDifferent_eq_different_iff k L hRatF).mpr fun w ↦
      Place.isTame_of_charZero k (RatFunc k) w
  have hhurw := TauCeti.hurwitz_genus_formula_ratFunc (k := k) (F := L) hkL
  rw [← htame] at hhurw
  -- The tame different is supported solely on the finite fibre over `Place.infty k`.
  let S_inf : Finset (Place k L) :=
    (Place.finite_setOf_restrict_eq k (RatFunc k) (Place.infty k)).toFinset
  have hS_inf : ∀ w : Place k L,
      w ∈ S_inf ↔ w.restrict k (RatFunc k) = Place.infty k := fun w ↦
    Set.Finite.mem_toFinset _
  have hdeg_diff :
      Divisor.degree (Divisor.tameDifferent k L hRatF) =
        ∑ w ∈ S_inf, ((Place.ramificationIdx (RatFunc k) w : ℤ) - 1) * (w.degree : ℤ) := by
    rw [Divisor.degree_eq_sum_support]
    have hsub : (Divisor.tameDifferent k L hRatF).support ⊆ S_inf := by
      intro w hw
      rw [Finsupp.mem_support_iff] at hw
      change (Divisor.tameDifferent k L hRatF).coeff w ≠ 0 at hw
      rw [Divisor.coeff_tameDifferent] at hw
      by_contra hnot
      have hne : w.restrict k (RatFunc k) ≠ Place.infty k := by
        rwa [hS_inf] at hnot
      have he1 := hunram w hne
      rw [he1] at hw
      simp at hw
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      change (Divisor.tameDifferent k L hRatF).coeff w * (w.degree : ℤ) = _
      rw [Divisor.coeff_tameDifferent]
    · intro w _ hw
      rw [Finsupp.notMem_support_iff.mp hw, zero_mul]
  -- Bound `deg(Diff) ≤ [L : k(u)] - 1` using `∑_{w | ∞} e_w f_w = [L : k(u)]`.
  have hfund :
      ∑ w ∈ S_inf, Place.ramificationIdx (RatFunc k) w * Place.relativeDegree k (RatFunc k) w =
        Module.finrank (RatFunc k) L :=
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
      k (RatFunc k) hRatF (Place.infty k) hS_inf
  have hdeg_eq : ∀ w ∈ S_inf, w.degree = Place.relativeDegree k (RatFunc k) w := by
    intro w hw
    have h := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) w
    rw [(hS_inf w).mp hw, Place.degree_infty, one_mul] at h
    exact h
  have hS_nonempty : S_inf.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hfund
    exact Module.finrank_pos.ne hfund
  have hsum_f_pos : 1 ≤ ∑ w ∈ S_inf, (Place.relativeDegree k (RatFunc k) w : ℤ) := by
    obtain ⟨w₀, hw₀⟩ := hS_nonempty
    have hf0 : 1 ≤ (Place.relativeDegree k (RatFunc k) w₀ : ℤ) := by
      exact_mod_cast Place.one_le_relativeDegree k (RatFunc k) w₀
    calc
      (1 : ℤ) ≤ (Place.relativeDegree k (RatFunc k) w₀ : ℤ) := hf0
      _ ≤ ∑ w ∈ S_inf, (Place.relativeDegree k (RatFunc k) w : ℤ) :=
        Finset.single_le_sum (f := fun w : Place k L ↦ (Place.relativeDegree k (RatFunc k) w : ℤ))
          (fun w _ ↦ Nat.cast_nonneg _) hw₀
  have hdiff_le : Divisor.degree (Divisor.tameDifferent k L hRatF) ≤
      (Module.finrank (RatFunc k) L : ℤ) - 1 := by
    rw [hdeg_diff]
    have hrew : ∑ w ∈ S_inf,
        ((Place.ramificationIdx (RatFunc k) w : ℤ) - 1) * (w.degree : ℤ) =
        (∑ w ∈ S_inf, (Place.ramificationIdx (RatFunc k) w : ℤ) *
            (Place.relativeDegree k (RatFunc k) w : ℤ)) -
          ∑ w ∈ S_inf, (Place.relativeDegree k (RatFunc k) w : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hdeg_eq w hw]
      ring
    rw [hrew]
    have hfundZ : ∑ w ∈ S_inf, (Place.ramificationIdx (RatFunc k) w : ℤ) *
        (Place.relativeDegree k (RatFunc k) w : ℤ) = (Module.finrank (RatFunc k) L : ℤ) := by
      exact_mod_cast hfund
    omega
  have hpos : 0 < Module.finrank (RatFunc k) L := Module.finrank_pos
  have hgenus_nonneg : (0 : ℤ) ≤ (genus k L : ℤ) := Nat.cast_nonneg _
  -- `2 g(L) - 2 = -2 [L : k(u)] + deg(Diff) ≤ -[L : k(u)] - 1` forces `[L : k(u)] ≤ 1`.
  omega

end HurwitzCriterion

/-! ### 3. Shear Polynomial Equivalence and the Shear Subfield `k(T, y - T x)` -/

section ShearSubfieldClosure

private lemma finsupp_fin2_sum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private lemma mvPoly_fin2_totalDegree {k : Type*} [CommRing k] (f : MvPolynomial (Fin 2) k) :
    f.totalDegree = f.support.sup (fun m ↦ m 0 + m 1) := by
  simp only [MvPolynomial.totalDegree, finsupp_fin2_sum]

private lemma coeff_X_pow_mul_linear_pow_top {A : Type*} [CommRing A]
    (t u : A) (a b : ℕ) :
    (Polynomial.X ^ a * (Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b).coeff (a + b) =
      t ^ b := by
  rw [Polynomial.coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, mul_comm _ (Polynomial.C t),
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih, mul_comm t (t ^ b),
      ← pow_succ]
    have hdeg : ((Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b * Polynomial.C u).natDegree
        ≤ b := by
      calc
        ((Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b * Polynomial.C u).natDegree
            ≤ ((Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b).natDegree +
              (Polynomial.C u).natDegree := Polynomial.natDegree_mul_le
        _ ≤ b * (Polynomial.C t * Polynomial.X + Polynomial.C u).natDegree + 0 := by
            rw [Polynomial.natDegree_C]
            gcongr
            exact Polynomial.natDegree_pow_le
        _ ≤ b * 1 + 0 := by
            gcongr
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
              (Polynomial.natDegree_C u ▸ Nat.zero_le 1))
        _ = b := by ring
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), add_zero]

private lemma natDegree_X_pow_mul_linear_pow_le {A : Type*} [CommRing A]
    (t u : A) (a b : ℕ) :
    (Polynomial.X ^ a * (Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b).natDegree ≤
      a + b := by
  calc
    (Polynomial.X ^ a * (Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b).natDegree
        ≤ (Polynomial.X ^ a : A[X]).natDegree +
          ((Polynomial.C t * Polynomial.X + Polynomial.C u) ^ b).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ a + b * (Polynomial.C t * Polynomial.X + Polynomial.C u).natDegree := by
        gcongr
        · exact Polynomial.natDegree_X_pow_le a
        · exact Polynomial.natDegree_pow_le
    _ ≤ a + b * 1 := by
        gcongr
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
          (Polynomial.natDegree_C u ▸ Nat.zero_le 1))
    _ = a + b := by ring

/-- Leading homogeneous coefficient of `f(X, t X + u) ∈ A[X]` at `X ^ f.totalDegree`. -/
lemma mvPoly_shear_coeff_totalDegree {k A : Type*} [CommRing k] [CommRing A]
    (φ : k →+* A) (t u : A) (f : MvPolynomial (Fin 2) k) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp φ)
        ![Polynomial.X, Polynomial.C t * Polynomial.X + Polynomial.C u] f).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m ↦ m 0 + m 1 = f.totalDegree),
        φ (f.coeff m) * t ^ (m 1) := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [RingHom.comp_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Polynomial.coeff_C_mul]
  have hle : m 0 + m 1 ≤ f.totalDegree := by
    rw [mvPoly_fin2_totalDegree]
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1) hm
  split_ifs with heq
  · rw [← heq, coeff_X_pow_mul_linear_pow_top]
  · have hlt : m 0 + m 1 < f.totalDegree := lt_of_le_of_ne hle heq
    have hdeg_lt : (Polynomial.X ^ m 0 *
        (Polynomial.C t * Polynomial.X + Polynomial.C u) ^ m 1).natDegree < f.totalDegree :=
      lt_of_le_of_lt (natDegree_X_pow_mul_linear_pow_le t u (m 0) (m 1)) hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]

/-- If `φ : k[X] →+* A` is injective, then for any nonzero `f ∈ k[X, Y]` and any `u ∈ A`,
the `X ^ f.totalDegree`-coefficient of `f(X, φ(T) X + u) ∈ A[X]` is nonzero. -/
lemma mvPoly_shear_coeff_totalDegree_ne_zero {k A : Type*} [CommRing k] [CommRing A]
    (φ : k[X] →+* A) (hφ : Function.Injective φ) (u : A)
    {f : MvPolynomial (Fin 2) k} (hf : f ≠ 0) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (φ.comp Polynomial.C))
        ![Polynomial.X, Polynomial.C (φ Polynomial.X) * Polynomial.X + Polynomial.C u] f).coeff
      f.totalDegree ≠ 0 := by
  rw [mvPoly_shear_coeff_totalDegree]
  let S := f.support.filter (fun m ↦ m 0 + m 1 = f.totalDegree)
  let hpoly : k[X] := ∑ m ∈ S, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1)
  have heq : (∑ m ∈ S, (φ.comp Polynomial.C) (f.coeff m) * (φ Polynomial.X) ^ (m 1)) =
      φ hpoly := by
    simp only [hpoly, map_sum, map_mul, map_pow, RingHom.comp_apply]
  rw [heq]
  have hS_nonempty : S.Nonempty := by
    have hsup : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup f.support hsup (fun m ↦ m 0 + m 1)
    refine ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, ?_⟩⟩
    rw [mvPoly_fin2_totalDegree, hmax]
  obtain ⟨m₀, hm₀S⟩ := hS_nonempty
  have hm₀_mem : m₀ ∈ f.support := (Finset.mem_filter.mp hm₀S).1
  have hm₀_deg : m₀ 0 + m₀ 1 = f.totalDegree := (Finset.mem_filter.mp hm₀S).2
  have hh0 : hpoly ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : k[X] ↦ p.coeff (m₀ 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    have hsum_eq : (∑ m ∈ S, (Polynomial.C (f.coeff m) * Polynomial.X ^ m 1).coeff (m₀ 1)) =
        f.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro m hmS hne
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1
        · exfalso
          apply hne
          have hm_deg : m 0 + m 1 = f.totalDegree := (Finset.mem_filter.mp hmS).2
          ext i
          fin_cases i
          · dsimp; omega
          · exact h1.symm
        · rfl
      · intro hnot; exact absurd hm₀S hnot
    rw [hsum_eq] at hc
    exact (MvPolynomial.mem_support_iff.mp hm₀_mem) hc
  intro hzero
  exact hh0 (hφ (hzero.trans (map_zero φ).symm))

/-- The explicit ring equivalence `k[T][U][X] ≃+* k[X, Y][T]` realizing the shear change of
variables `U ↦ Y - X T`, `X ↦ X`, `T ↦ T` with inverse `Y ↦ U + T X`. -/
def shearPolyEquiv (k : Type*) [CommRing k] :
    k[X][X][X] ≃+* (MvPolynomial (Fin 2) k)[X] :=
  let fwd₁ : k[X] →+* (MvPolynomial (Fin 2) k)[X] :=
    Polynomial.mapRingHom MvPolynomial.C
  let fwd₂ : k[X][X] →+* (MvPolynomial (Fin 2) k)[X] :=
    Polynomial.eval₂RingHom fwd₁
      (Polynomial.C (MvPolynomial.X 1) - Polynomial.C (MvPolynomial.X 0) * Polynomial.X)
  let fwd : k[X][X][X] →+* (MvPolynomial (Fin 2) k)[X] :=
    Polynomial.eval₂RingHom fwd₂ (Polynomial.C (MvPolynomial.X 0))
  let bwd₁ : MvPolynomial (Fin 2) k →+* k[X][X][X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
      ![Polynomial.X, Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C Polynomial.X) *
        Polynomial.X]
  let bwd : (MvPolynomial (Fin 2) k)[X] →+* k[X][X][X] :=
    Polynomial.eval₂RingHom bwd₁ (Polynomial.C (Polynomial.C Polynomial.X))
  { toFun := fwd
    invFun := bwd
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add
    left_inv := fun p ↦ by
      change bwd.comp fwd p = RingHom.id _ p
      congr 1
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c
            simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
          · simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
        · simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
      · simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
    right_inv := fun q ↦ by
      change fwd.comp bwd q = RingHom.id _ q
      congr 1
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro c
          simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
        · intro i
          fin_cases i <;> simp [fwd, fwd₂, fwd₁, bwd, bwd₁]
      · simp [fwd, fwd₂, fwd₁, bwd, bwd₁] }

@[simp]
lemma shearPolyEquiv_C_C (k : Type*) [CommRing k] (p : k[X]) :
    shearPolyEquiv k (Polynomial.C (Polynomial.C p)) = p.map MvPolynomial.C := by
  simp [shearPolyEquiv]

@[simp]
lemma shearPolyEquiv_C_X (k : Type*) [CommRing k] :
    shearPolyEquiv k (Polynomial.C Polynomial.X) =
      Polynomial.C (MvPolynomial.X 1) - Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
  simp [shearPolyEquiv]

@[simp]
lemma shearPolyEquiv_X (k : Type*) [CommRing k] :
    shearPolyEquiv k Polynomial.X = Polynomial.C (MvPolynomial.X 0) := by
  simp [shearPolyEquiv]

@[simp]
lemma shearPolyEquiv_symm_C (k : Type*) [CommRing k] (f : MvPolynomial (Fin 2) k) :
    (shearPolyEquiv k).symm (Polynomial.C f) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
        ![Polynomial.X, Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C Polynomial.X) *
          Polynomial.X] f := by
  simp [shearPolyEquiv]

@[simp]
lemma shearPolyEquiv_symm_X (k : Type*) [CommRing k] :
    (shearPolyEquiv k).symm Polynomial.X = Polynomial.C (Polynomial.C Polynomial.X) := by
  simp [shearPolyEquiv]

private lemma irreducible_C_of_irreducible {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (ha : Irreducible a) : Irreducible (Polynomial.C a) := by
  refine ⟨fun hu ↦ ha.not_isUnit (Polynomial.isUnit_C.mp hu), fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h ↦ ha.ne_zero (by
    rw [h, zero_mul] at hpq
    exact Polynomial.C_eq_zero.mp hpq)
  have hq0 : q ≠ 0 := fun h ↦ ha.ne_zero (by
    rw [h, mul_zero] at hpq
    exact Polynomial.C_eq_zero.mp hpq)
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, Polynomial.natDegree_C]
  have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  rw [hp_eq, hq_eq, ← Polynomial.C_mul] at hpq
  rcases ha.isUnit_or_isUnit (Polynomial.C_injective hpq) with hu | hu
  · exact Or.inl (hp_eq ▸ Polynomial.isUnit_C.mpr hu)
  · exact Or.inr (hq_eq ▸ Polynomial.isUnit_C.mpr hu)

/-- For an irreducible polynomial `q ∈ k(T)[U]` over a field `k` of characteristic zero, clearing
denominators and dividing by content yields a primitive irreducible `G ∈ k[T][U]` whose sheared
polynomial `H_K = G(T, y - T x) ∈ K[T]` is squarefree over any field extension `K / k(x, y)`. -/
lemma exists_primPart_shear_squarefree {k K : Type*} [Field k] [CharZero k] [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    {q : (RatFunc k)[X]} (hq : Irreducible q) :
    ∃ (G : k[X][X]) (c : RatFunc k), c ≠ 0 ∧
      G.map (algebraMap k[X] (RatFunc k)) = Polynomial.C c * q ∧
      Squarefree (((shearPolyEquiv k (Polynomial.C G)).map
        (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)))).map
        (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K)) := by
  classical
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  -- Clear `T`-denominators and take the primitive part in `k[T][U]`.
  let G₀ : k[X][X] := IsLocalization.integerNormalization (nonZeroDivisors k[X]) q
  obtain ⟨d₀, hd₀, hd₀_spec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) q
  have hdF : algebraMap k[X] (RatFunc k) d₀ ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero hd₀
      (IsFractionRing.injective k[X] (RatFunc k) (h.trans (map_zero _).symm))
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0
    have hsmul : (d₀ : k[X]) • q = 0 := by
      dsimp only [G₀] at h0; rw [← hd₀_spec, h0, Polynomial.map_zero]
    rw [Algebra.smul_def] at hsmul
    exact hq.ne_zero ((mul_eq_zero.mp hsmul).resolve_left (Polynomial.C_ne_zero.mpr hdF))
  let G : k[X][X] := G₀.primPart
  have hG_prim : G.IsPrimitive := Polynomial.isPrimitive_primPart G₀
  have hcont_ne : G₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hG₀_ne
  have hcf : algebraMap k[X] (RatFunc k) G₀.content ≠ 0 := fun h ↦
    hcont_ne (IsFractionRing.injective k[X] (RatFunc k) (h.trans (map_zero _).symm))
  let c : RatFunc k :=
    algebraMap k[X] (RatFunc k) d₀ / algebraMap k[X] (RatFunc k) G₀.content
  have hc_ne : c ≠ 0 := div_ne_zero hdF hcf
  have hG_map : G.map (algebraMap k[X] (RatFunc k)) = Polynomial.C c * q := by
    have h1 : Polynomial.C (algebraMap k[X] (RatFunc k) G₀.content) *
        G.map (algebraMap k[X] (RatFunc k)) =
        Polynomial.C (algebraMap k[X] (RatFunc k) d₀) * q := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, ← G₀.eq_C_content_mul_primPart]
      simpa [G₀, Algebra.smul_def] using hd₀_spec
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcf)
    rw [h1, ← mul_assoc, ← Polynomial.C_mul]
    simp [c, mul_div_cancel₀ _ hcf]
  have hG_irred : Irreducible G := by
    rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)
      hG_prim, hG_map]
    exact (Associated.irreducible
      ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)).unit,
        by simp [mul_comm]⟩ hq)
  have hG_deg : 1 ≤ G.natDegree := by
    have hq_deg : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hq0 : q.coeff 0 ≠ 0 := fun hz ↦ hq.ne_zero (by rw [hqC, hz, Polynomial.C_0])
      exact hq.not_isUnit (by rw [hqC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq0))
    have hmap_deg : (G.map (algebraMap k[X] (RatFunc k))).natDegree = q.natDegree := by
      rw [hG_map, Polynomial.natDegree_C_mul hc_ne]
    have hle : (G.map (algebraMap k[X] (RatFunc k))).natDegree ≤ G.natDegree :=
      Polynomial.natDegree_map_le
    omega
  -- Transport irreducibility across `shearPolyEquiv k` to `R₂[T]`.
  let H_R₂ : R₂[X] := shearPolyEquiv k (Polynomial.C G)
  have hH_irred : Irreducible H_R₂ :=
    (MulEquiv.irreducible_iff (shearPolyEquiv k).toMulEquiv).mpr
      (irreducible_C_of_irreducible hG_irred)
  -- Show `1 ≤ H_R₂.natDegree`: if `H_R₂ = C f`, then `f(X, T X + U) = C G` has `X`-deg `0`,
  -- forcing `f.totalDegree = 0`, so `G ∈ k`, contradicting `1 ≤ G.natDegree`.
  have hH_deg : 1 ≤ H_R₂.natDegree := by
    by_contra hlt
    have hdeg0 : H_R₂.natDegree = 0 := by omega
    let f : R₂ := H_R₂.coeff 0
    have hHf : H_R₂ = Polynomial.C f := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hf_ne : f ≠ 0 := fun h ↦ hH_irred.ne_zero (by rw [hHf, h, Polynomial.C_0])
    have hsymm : (shearPolyEquiv k).symm (Polynomial.C f) = Polynomial.C G := by
      rw [← hHf]
      exact (shearPolyEquiv k).symm_apply_apply (Polynomial.C G)
    have hf_tdeg : f.totalDegree = 0 := by
      by_contra htd
      have hpos : 0 < f.totalDegree := Nat.pos_of_ne_zero htd
      have hcoeff0 : ((shearPolyEquiv k).symm (Polynomial.C f)).coeff f.totalDegree = 0 := by
        simp only [hsymm, Polynomial.coeff_C, Nat.ne_of_gt hpos, ↓reduceIte]
      have hne0 := mvPoly_shear_coeff_totalDegree_ne_zero
        (Polynomial.C : k[X] →+* k[X][X]) Polynomial.C_injective Polynomial.X hf_ne
      rw [shearPolyEquiv_symm_C] at hcoeff0
      have heq_eval : MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
          ![Polynomial.X, Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C Polynomial.X) *
            Polynomial.X] f =
          MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
            ![Polynomial.X, Polynomial.C (Polynomial.C Polynomial.X) * Polynomial.X +
              Polynomial.C Polynomial.X] f := by
        congr 2; funext i; fin_cases i <;> simp [add_comm]
      rw [heq_eval] at hcoeff0
      exact hne0 hcoeff0
    have hfC : f = MvPolynomial.C (f.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf_tdeg
    rw [hfC, shearPolyEquiv_symm_C, MvPolynomial.eval₂Hom_C] at hsymm
    have hGC : G = Polynomial.C (Polynomial.C (f.coeff 0)) := Polynomial.C_injective hsymm.symm
    have : G.natDegree = 0 := by rw [hGC, Polynomial.natDegree_C]
    omega
  -- An irreducible polynomial of degree `≥ 1` in the UFD `R₂[T]` is primitive.
  have hH_prim : H_R₂.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨s, hs⟩ := hr
    rcases hH_irred.isUnit_or_isUnit hs with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hs0 : s ≠ 0 := hu.ne_zero
      have hC0 : Polynomial.C r ≠ 0 := fun h0 ↦ hH_irred.ne_zero (by rw [hs, h0, zero_mul])
      have hdeg_s : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg_H : H_R₂.natDegree = 0 := by
        rw [hs, Polynomial.natDegree_mul hC0 hs0, Polynomial.natDegree_C, hdeg_s]
      omega
  -- By Gauss's lemma, `H_R₂` stays irreducible in `K₀[T]`, hence separable in `K₀[T]` (`CharZero`),
  -- hence separable and squarefree in `K[T]`.
  have hH₀_irred : Irreducible (H_R₂.map (algebraMap R₂ K₀)) :=
    hH_prim.irreducible_iff_irreducible_map_fraction_map.mp hH_irred
  have _ : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k K₀).injective
  have hH₀_sep : (H_R₂.map (algebraMap R₂ K₀)).Separable := hH₀_irred.separable
  have hHK_sep : ((H_R₂.map (algebraMap R₂ K₀)).map (algebraMap K₀ K)).Separable :=
    (Polynomial.separable_map (algebraMap K₀ K)).mpr hH₀_sep
  exact ⟨G, c, hc_ne, hG_map, hHK_sep.squarefree⟩

/-- Embedding of the shear subfield `k(T)(u) →+* K(T)` sending `T ↦ T` and `u ↦ y - T x`. -/
def shearHom (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] :
    RatFunc (RatFunc k) →+* RatFunc K :=
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  let u : RatFunc K := RatFunc.C y - RatFunc.X * RatFunc.C x
  let ev : (RatFunc k)[X] →+* RatFunc K := Polynomial.eval₂RingHom (ratFuncMapHom k K) u
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0
    -- Clear `T`-denominators to get nonzero `G ∈ k[T][U]` with `G(T, y - T x) = 0`.
    let G : k[X][X] := IsLocalization.integerNormalization (nonZeroDivisors k[X]) q
    obtain ⟨d₀, hd₀, hd₀_spec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) q
    have hG0 : G ≠ 0 := by
      intro h0
      have hsmul : (d₀ : k[X]) • q = 0 := by
        dsimp only [G] at h0; rw [← hd₀_spec, h0, Polynomial.map_zero]
      rw [Algebra.smul_def] at hsmul
      have hdF : algebraMap k[X] (RatFunc k) d₀ ≠ 0 := fun h ↦
        nonZeroDivisors.ne_zero hd₀
          (IsFractionRing.injective k[X] (RatFunc k) (h.trans (map_zero _).symm))
      exact hq0 ((mul_eq_zero.mp hsmul).resolve_left (Polynomial.C_ne_zero.mpr hdF))
    have hGeval : ev (G.map (algebraMap k[X] (RatFunc k))) = 0 := by
      have hmap : G.map (algebraMap k[X] (RatFunc k)) =
          Polynomial.C (algebraMap k[X] (RatFunc k) d₀) * q := by
        simpa [G, Algebra.smul_def] using hd₀_spec
      rw [hmap, map_mul, hq, mul_zero]
    -- Compare `ev (G.map ...)` with the image of `shearPolyEquiv k (C G) ∈ R₂[T]` in `K(T)`.
    have hcompat : ev (G.map (algebraMap k[X] (RatFunc k))) =
        algebraMap K[X] (RatFunc K)
          (((shearPolyEquiv k (Polynomial.C G)).map (algebraMap R₂ K₀)).map
            (algebraMap K₀ K)) := by
      let lhs : k[X][X] →+* RatFunc K :=
        ev.comp (Polynomial.mapRingHom (algebraMap k[X] (RatFunc k)))
      let rhs : k[X][X] →+* RatFunc K :=
        (((algebraMap K[X] (RatFunc K)).comp
          (Polynomial.mapRingHom (algebraMap K₀ K))).comp
          (Polynomial.mapRingHom (algebraMap R₂ K₀))).comp
          ((shearPolyEquiv k).toRingHom.comp Polynomial.C)
      change lhs G = rhs G
      congr 1
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp only [lhs, rhs, ev, R₂, K₀, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RatFunc.algebraMap_C, ratFuncMapHom_C, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, shearPolyEquiv_C_C, MvPolynomial.C_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k)
              (FractionRing (MvPolynomial (Fin 2) k)),
            ← IsScalarTower.algebraMap_apply k (FractionRing (MvPolynomial (Fin 2) k)) K]
        · simp only [lhs, rhs, ev, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RatFunc.algebraMap_X, ratFuncMapHom_X, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, shearPolyEquiv_C_C, Polynomial.map_X]
      · simp only [lhs, rhs, ev, u, x, y, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, shearPolyEquiv_C_X,
          Polynomial.map_C, map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          mul_comm (RatFunc.X : RatFunc K)]
    rw [hcompat] at hGeval
    have hH0 : shearPolyEquiv k (Polynomial.C G) = 0 := by
      have h1 := IsFractionRing.injective K[X] (RatFunc K) (hGeval.trans (map_zero _).symm)
      have h2 := Polynomial.map_injective _ (algebraMap K₀ K).injective
        (h1.trans (Polynomial.map_zero _).symm)
      exact Polynomial.map_injective _ (IsFractionRing.injective R₂ K₀)
        (h2.trans (Polynomial.map_zero _).symm)
    have hCG0 : Polynomial.C G = 0 := (shearPolyEquiv k).injective (hH0.trans (map_zero _).symm)
    exact hG0 (Polynomial.C_injective (hCG0.trans Polynomial.C_0.symm))
  IsFractionRing.lift hev_inj

lemma shearHom_algebraMap (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] (p : (RatFunc k)[X]) :
    shearHom k K (algebraMap (RatFunc k)[X] (RatFunc (RatFunc k)) p) =
      Polynomial.eval₂RingHom (ratFuncMapHom k K)
        (RatFunc.C (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K
            (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))) -
          RatFunc.X * RatFunc.C (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K
            (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0)))) p := by
  unfold shearHom
  exact IsFractionRing.lift_algebraMap _ p

@[simp]
lemma shearHom_C (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] (a : RatFunc k) :
    shearHom k K (RatFunc.C a) = ratFuncMapHom k K a := by
  rw [← RatFunc.algebraMap_C, shearHom_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

@[simp]
lemma shearHom_X (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] :
    shearHom k K RatFunc.X =
      RatFunc.C (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K
          (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1))) -
        RatFunc.X * RatFunc.C (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K
          (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))) := by
  rw [← RatFunc.algebraMap_X, shearHom_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- `RatFunc.C x` is transcendental over the image of `shearHom k K` in `RatFunc K`. -/
lemma transcendental_C_x_over_shearHom (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] :
    Function.Injective (Polynomial.eval₂RingHom (shearHom k K)
      (RatFunc.C (algebraMap (FractionRing (MvPolynomial (Fin 2) k)) K
        (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0))))) := by
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  let F₁ := RatFunc (RatFunc k)
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  -- Clear `u`-denominators: get nonzero `P₁ ∈ k(T)[U][X]` evaluating to `0` at `(u, x)`.
  let P₁ : (RatFunc k)[X][X] :=
    IsLocalization.integerNormalization (nonZeroDivisors (RatFunc k)[X]) P
  obtain ⟨d₁, hd₁, hd₁_spec⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (RatFunc k)[X]) P
  have hP₁0 : P₁ ≠ 0 := by
    intro h0
    have hsmul : (d₁ : (RatFunc k)[X]) • P = 0 := by
      dsimp only [P₁] at h0; rw [← hd₁_spec, h0, Polynomial.map_zero]
    rw [Algebra.smul_def] at hsmul
    have hdF : algebraMap (RatFunc k)[X] F₁ d₁ ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero hd₁
        (IsFractionRing.injective (RatFunc k)[X] F₁ (h.trans (map_zero _).symm))
    exact hP0 ((mul_eq_zero.mp hsmul).resolve_left (Polynomial.C_ne_zero.mpr hdF))
  -- Clear `T`-denominators across all coefficients of `P₁` simultaneously!
  have hclear : ∃ (d₂ : k[X]) (P₂ : k[X][X][X]), d₂ ≠ 0 ∧
      P₂.map (Polynomial.mapRingHom (algebraMap k[X] (RatFunc k))) =
        Polynomial.C (Polynomial.C (algebraMap k[X] (RatFunc k) d₂)) * P₁ := by
    let den : ℕ → k[X] := fun i ↦
      (IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) (P₁.coeff i)).choose
    have hden_ne : ∀ i, den i ≠ 0 := fun i ↦
      nonZeroDivisors.ne_zero
        (IsLocalization.integerNormalization_spec (nonZeroDivisors k[X])
          (P₁.coeff i)).choose_spec.1
    let d₂ : k[X] := ∏ i ∈ P₁.support, den i
    have hd₂0 : d₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden_ne i
    let coeff_lift : ℕ → k[X][X] := fun i ↦
      if hi : i ∈ P₁.support then
        Polynomial.C (∏ j ∈ P₁.support.erase i, den j) *
          IsLocalization.integerNormalization (nonZeroDivisors k[X]) (P₁.coeff i)
      else 0
    let P₂ : k[X][X][X] := ∑ i ∈ P₁.support, Polynomial.C (coeff_lift i) * Polynomial.X ^ i
    refine ⟨d₂, P₂, hd₂0, ?_⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [P₂]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ∈ P₁.support
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, coeff_lift, hi, ↓reduceDIte,
          Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C]
        have hspec :=
          (IsLocalization.integerNormalization_spec (nonZeroDivisors k[X])
            (P₁.coeff i)).choose_spec.2
        have hspec' :
            (IsLocalization.integerNormalization (nonZeroDivisors k[X]) (P₁.coeff i)).map
              (algebraMap k[X] (RatFunc k)) =
            Polynomial.C (algebraMap k[X] (RatFunc k) (den i)) * P₁.coeff i := by
          simpa [den, Algebra.smul_def] using hspec
        rw [hspec', ← mul_assoc, ← Polynomial.C_mul, ← map_mul, mul_comm _ (den i),
          Finset.mul_prod_erase _ _ hi]
      · intro j _ hji; simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm hji, ↓reduceIte]
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
      intro j hj
      have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [Polynomial.coeff_C_mul_X_pow, hji, ↓reduceIte]
  obtain ⟨d₂, P₂, hd₂0, hP₂_map⟩ := hclear
  have hP₂0 : P₂ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP₂_map
    have hd₂F : Polynomial.C (algebraMap k[X] (RatFunc k) d₂) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (fun h ↦
        hd₂0 (IsFractionRing.injective k[X] (RatFunc k) (h.trans (map_zero _).symm)))
    exact hP₁0 ((mul_eq_zero.mp hP₂_map.symm).resolve_left (Polynomial.C_ne_zero.mpr hd₂F))
  -- Evaluate `P₂` via `shearPolyEquiv k`: its image in `K(T)` equals `0`!
  have hP₂_eval : (Polynomial.eval₂RingHom (shearHom k K) (RatFunc.C x))
      ((P₂.map (Polynomial.mapRingHom (algebraMap k[X] (RatFunc k)))).map
        (algebraMap (RatFunc k)[X] F₁)) = 0 := by
    rw [hP₂_map, Polynomial.map_mul, Polynomial.map_C, map_mul]
    have hP₁_map : P₁.map (algebraMap (RatFunc k)[X] F₁) =
        Polynomial.C (algebraMap (RatFunc k)[X] F₁ d₁) * P := by
      simpa [P₁, Algebra.smul_def] using hd₁_spec
    rw [hP₁_map, map_mul, hP, mul_zero, mul_zero]
  have hcompat : (Polynomial.eval₂RingHom (shearHom k K) (RatFunc.C x))
      ((P₂.map (Polynomial.mapRingHom (algebraMap k[X] (RatFunc k)))).map
        (algebraMap (RatFunc k)[X] F₁)) =
      algebraMap K[X] (RatFunc K)
        (((shearPolyEquiv k P₂).map (algebraMap R₂ K₀)).map (algebraMap K₀ K)) := by
    let lhs : k[X][X][X] →+* RatFunc K :=
      ((Polynomial.eval₂RingHom (shearHom k K) (RatFunc.C x)).comp
        (Polynomial.mapRingHom (algebraMap (RatFunc k)[X] F₁))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k[X] (RatFunc k))))
    let rhs : k[X][X][X] →+* RatFunc K :=
      (((algebraMap K[X] (RatFunc K)).comp
        (Polynomial.mapRingHom (algebraMap K₀ K))).comp
        (Polynomial.mapRingHom (algebraMap R₂ K₀))).comp
        (shearPolyEquiv k).toRingHom
    change lhs P₂ = rhs P₂
    congr 1
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp only [lhs, rhs, F₁, R₂, K₀, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RatFunc.algebraMap_C, shearHom_C, ratFuncMapHom_C, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, shearPolyEquiv_C_C, MvPolynomial.C_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k)
              (FractionRing (MvPolynomial (Fin 2) k)),
            ← IsScalarTower.algebraMap_apply k (FractionRing (MvPolynomial (Fin 2) k)) K]
        · simp only [lhs, rhs, F₁, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X, shearHom_C, ratFuncMapHom_X,
            RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, shearPolyEquiv_C_C,
            Polynomial.map_X]
      · simp only [lhs, rhs, F₁, R₂, K₀, x, RingHom.comp_apply, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RatFunc.algebraMap_X, shearHom_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          shearPolyEquiv_C_X, map_sub, map_mul, RatFunc.algebraMap_C,
          mul_comm (RatFunc.X : RatFunc K)]
    · simp only [lhs, rhs, x, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, shearPolyEquiv_X, Polynomial.map_C, RatFunc.algebraMap_C]
  rw [hcompat] at hP₂_eval
  have h1 := IsFractionRing.injective K[X] (RatFunc K) (hP₂_eval.trans (map_zero _).symm)
  have h2 := Polynomial.map_injective _ (algebraMap K₀ K).injective
    (h1.trans (Polynomial.map_zero _).symm)
  have h3 := Polynomial.map_injective _ (IsFractionRing.injective R₂ K₀)
    (h2.trans (Polynomial.map_zero _).symm)
  exact hP₂0 ((shearPolyEquiv k).injective (h3.trans (map_zero _).symm))

end ShearSubfieldClosure

end

end AlgebraicGeometry.K3Projective
