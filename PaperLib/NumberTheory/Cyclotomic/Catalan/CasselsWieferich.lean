module

public import Mathlib.Tactic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsDivisibility

@[expose] public section

namespace PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich

open scoped NumberField

/-!
# Cassels Divisibility Relations and Double Wieferich Criterion for Exponential Differences

This module develops two foundational results for the exponential Diophantine equation
`x ^ p - y ^ q = 1` in nonzero integers `x, y` and distinct odd primes `p, q`:

1. **Cassels's Divisibility Relations**:
   - Geometric sum divisibility and Lifting-the-Exponent for `(x ^ p - 1) / (x - 1)` when `p` is an
     odd prime.
   - Coprime `q`-th power factorizations of `x ^ p - 1 = y ^ q` both when `p ∤ y` and when `p ∣ y`,
     yielding `x - 1 = p ^ (q - 1) * a ^ q` and `∑ i < p, x ^ i = p * u ^ q` in the divisible case.
   - Cassels's divisibility theorem: `min(p, q)` divides the opposite base (`p < q → p ∣ y` and
     `q < p → q ∣ x`), proved for all signed integer solutions via sharp binomial-power sandwiches.
   - Cassels lower bounds and the sandwich relations when `p < q` and `q ∤ x`.

2. **Double Wieferich Criterion via Cyclotomic Fields**:
   - The definition and symmetry of double Wieferich pairs `(p, q)`.
   - The elementary lift: `q ^ 2 ∣ x` together with `∑ i < p, x ^ i = p * u ^ q` and `gcd(q, u) = 1`
     implies `p ^ (q - 1) ≡ 1 [MOD q ^ 2]`.
   - Cyclotomic ideal factorization in `𝓞 (CyclotomicField p ℚ)`: `(x - ζ) = (1 - ζ) * 𝔞 ^ q`.
   - The Euler-Fermat congruence `(γ ^ q) ^ (q ^ (p - 1) - 1) ≡ 1 [mod q ^ 2]` in `𝓞 K` and the
     cyclotomic unit-ratio identity `ε ^ (q ^ (p - 1) - 1) = (σ (-1) ε) ^ (q ^ (p - 1) - 1)`.
   - The general Galois-annihilator theorem: any Galois-module element `θ` annihilating `[𝔞]` whose
     antisymmetric coefficients `θ a - θ (-a)` are not constant modulo `q` forces `q ^ 2 ∣ x` and
     `p ^ (q - 1) ≡ 1 [MOD q ^ 2]`.
   - Unconditional consequence when `q` does not divide the class number of `ℚ(ζ_p)`, and the
     explicit criterion for the Stickelberger element `θ₂`.
-/

/-! ### Section 6: Cyclotomic Ideal Factorization in `𝓞 (CyclotomicField p ℚ)` -/

section Cyclotomic

/-- Existence of a primitive `p`-th root of unity in the ring of integers of
`CyclotomicField p ℚ`. -/
lemma exists_zeta_ringOfIntegers (p : ℕ) [Fact p.Prime] :
    ∃ ζ : 𝓞 (CyclotomicField p ℚ), IsPrimitiveRoot ζ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne'⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  exact ⟨hζ.toInteger, hζ.toInteger_isPrimitiveRoot⟩

/-- Existence of the Galois action of `(ZMod p)ˣ` by ring automorphisms of
`𝓞 (CyclotomicField p ℚ)` sending `ζ ↦ ζ ^ a.val.val`. -/
lemma exists_galoisAction_ringOfIntegers (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    ∃ σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)),
      ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val := by
  let K := CyclotomicField p ℚ
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  have hζK : IsPrimitiveRoot (ζ : K) p :=
    hζ.map_of_injective (f := algebraMap (𝓞 K) K) Subtype.val_injective
  let pb : PowerBasis ℚ K := hζK.powerBasis ℚ
  let pba (a : (ZMod p)ˣ) : PowerBasis ℚ K :=
    (hζK.pow_of_coprime a.val.val (ZMod.val_coe_unit_coprime a)).powerBasis ℚ
  have hmin : ∀ a : (ZMod p)ˣ, minpoly ℚ pb.gen = minpoly ℚ (pba a).gen := fun a => by
    have hζKa := hζK.pow_of_coprime a.val.val (ZMod.val_coe_unit_coprime a)
    change minpoly ℚ (hζK.powerBasis ℚ).gen = minpoly ℚ (hζKa.powerBasis ℚ).gen
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← hζK.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hζKa.minpoly_eq_cyclotomic_of_irreducible hirr]
  let eFun (a : (ZMod p)ˣ) : K ≃ₐ[ℚ] K := pb.equivOfMinpoly (pba a) (hmin a)
  have heFun_zeta : ∀ a : (ZMod p)ˣ, eFun a (ζ : K) = (ζ : K) ^ a.val.val := fun a => by
    have h1 : eFun a pb.gen = (pba a).gen := pb.equivOfMinpoly_gen (pba a) (hmin a)
    simpa [pb, pba, IsPrimitiveRoot.powerBasis_gen] using h1
  have heFun_one : eFun 1 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply pb.algHom_ext
    have hgen : pb.gen = (ζ : K) := IsPrimitiveRoot.powerBasis_gen ℚ hζK
    rw [hgen, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, heFun_zeta 1]
    simp [ZMod.val_one]
  have heFun_mul : ∀ a b : (ZMod p)ˣ, eFun (a * b) = eFun a * eFun b := fun a b => by
    apply AlgEquiv.coe_toAlgHom_injective
    apply pb.algHom_ext
    have hgen : pb.gen = (ζ : K) := IsPrimitiveRoot.powerBasis_gen ℚ hζK
    rw [hgen, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, heFun_zeta (a * b)]
    change (ζ : K) ^ (a * b).val.val = eFun a (eFun b (ζ : K))
    rw [heFun_zeta b, map_pow, heFun_zeta a, ← pow_mul]
    have hmod : (a * b).val.val = (a.val.val * b.val.val) % p := by
      simpa [Units.val_mul] using ZMod.val_mul (a : ZMod p) (b : ZMod p)
    rw [hmod]
    conv_rhs => rw [← Nat.mod_add_div (a.val.val * b.val.val) p]
    rw [pow_add, pow_mul, hζK.pow_eq_one, one_pow, mul_one]
  let σ : (ZMod p)ˣ →* (𝓞 K ≃+* 𝓞 K) :=
    { toFun := fun a => NumberField.RingOfIntegers.mapRingEquiv (eFun a).toRingEquiv
      map_one' := by
        ext x
        change (eFun 1 (x : K) : K) = (x : K)
        rw [heFun_one]
        rfl
      map_mul' := fun a b => by
        ext x
        change (eFun (a * b) (x : K) : K) = eFun a (eFun b (x : K))
        rw [heFun_mul]
        rfl }
  refine ⟨σ, fun a => ?_⟩
  apply Subtype.ext
  change eFun a (ζ : K) = ((ζ ^ a.val.val : 𝓞 K) : K)
  simp [heFun_zeta a]

/-- Cyclotomic factorization of the geometric sum in `𝓞 (CyclotomicField p ℚ)`:
`∏ k ∈ Finset.Ico 1 p, ((x : 𝓞 K) - ζ ^ k) = ∑ i ∈ Finset.range p, (x : 𝓞 K) ^ i`. -/
lemma prod_sub_zeta_pow_eq_geom_sum (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) (x : ℤ) :
    ∏ k ∈ Finset.Ico 1 p, ((x : 𝓞 (CyclotomicField p ℚ)) - ζ ^ k) =
      ∑ i ∈ Finset.range p, (x : 𝓞 (CyclotomicField p ℚ)) ^ i := by
  classical
  let R := 𝓞 (CyclotomicField p ℚ)
  have hp : p.Prime := Fact.out
  let f : Polynomial R := Polynomial.X ^ p - 1
  let g : Polynomial R := ∏ k ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ k))
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hf_deg : f.natDegree = p := by
    change (Polynomial.X ^ p - 1 : Polynomial R).natDegree = p
    rw [← map_one Polynomial.C]
    exact Polynomial.natDegree_X_pow_sub_C 1
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
  have hg_deg : g.natDegree = p := by
    rw [Polynomial.natDegree_prod _ _ (fun k _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hfg_eq : f = g := by
    by_contra hne
    have hfg : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (f - g).natDegree < p := by
      have hle : (f - g).natDegree ≤ p :=
        le_trans (Polynomial.natDegree_sub_le f g) (by simp [hf_deg, hg_deg])
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hcoeff : (f - g).coeff p ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hfg
        rwa [Polynomial.leadingCoeff, heq] at hlc
      have hzero : (f - g).coeff p = 0 := by
        rw [Polynomial.coeff_sub]
        have hf_c : f.coeff p = 1 := by
          have h := hf_monic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hf_deg] at h
        have hg_c : g.coeff p = 1 := by
          have h := hg_monic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hg_deg] at h
        rw [hf_c, hg_c, sub_self]
      exact hcoeff hzero
    let S : Finset R := (Finset.range p).image (fun k => ζ ^ k)
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have hS_roots : S.val ⊆ (f - g).roots := by
      intro r hr
      rw [Polynomial.mem_roots hfg, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (show r ∈ S from hr)
      simp only [f, g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C]
      have h1 : (ζ ^ k) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have h2 : ∏ i ∈ Finset.range p, (ζ ^ k - ζ ^ i) = 0 :=
        Finset.prod_eq_zero hk (sub_self _)
      rw [h1, sub_self, h2]
    have hp_le : p ≤ (f - g).natDegree := by
      calc p = S.val.card := hS_card.symm
        _ ≤ (f - g).roots.card :=
            Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_roots)
        _ ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
    omega
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  have hg_split : g = (Polynomial.X - 1) *
      ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    simp only [g, hrange, Finset.prod_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 p),
      pow_zero, map_one]
  have hf_split : f = (Polynomial.X - 1) * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    simp only [f]
    rw [mul_comm, geom_sum_mul]
  have hX1 : (Polynomial.X - 1 : Polynomial R) ≠ 0 := by
    intro h
    have := congr_arg (Polynomial.eval 0) h
    simp at this
  have hpoly : ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    apply mul_left_cancel₀ hX1
    rw [← hg_split, ← hf_split, hfg_eq]
  have heval := congr_arg (Polynomial.evalRingHom (x : R)) hpoly
  simpa [map_prod, map_sum] using heval

/-- The product `∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k)` equals `p` in `𝓞 (CyclotomicField p ℚ)`. -/
lemma prod_one_sub_zeta_pow_eq_prime (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k) = (p : 𝓞 (CyclotomicField p ℚ)) := by
  simpa using prod_sub_zeta_pow_eq_geom_sum p ζ hζ 1

/-- For `1 ≤ k < p`, `1 - ζ ^ k` divides `p` in `𝓞 (CyclotomicField p ℚ)`. -/
lemma one_sub_zeta_pow_dvd_prime (p : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) :
    1 - ζ ^ k ∣ (p : 𝓞 (CyclotomicField p ℚ)) := by
  rw [← prod_one_sub_zeta_pow_eq_prime p ζ hζ]
  exact Finset.dvd_prod_of_mem (fun j => 1 - ζ ^ j) (Finset.mem_Ico.mpr ⟨hk1, hkp⟩)

/-- Cyclotomic ideal `q`-th power factorization: if `p` is an odd prime dividing `x - 1` and
`∑ i < p, x ^ i = p * u ^ q` with `u ≠ 0`, then there exists an ideal `𝔞` of
`𝓞 (CyclotomicField p ℚ)` such that `Ideal.span {x - ζ} = Ideal.span {1 - ζ} * 𝔞 ^ q` and
`𝔞` is coprime to `Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}` whenever `IsCoprime (q : ℤ) u`. -/
lemma exists_ideal_pow_eq_sub_zeta (p q : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hq : q.Prime) (_hqp : q ≠ p)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (x u : ℤ) (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q)
    (hcop_qu : IsCoprime (q : ℤ) u) :
    ∃ 𝔞 : Ideal (𝓞 (CyclotomicField p ℚ)),
      Ideal.span {((x : 𝓞 (CyclotomicField p ℚ)) - ζ)} =
        Ideal.span {(1 - ζ)} * 𝔞 ^ q ∧
      IsCoprime 𝔞 (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}) := by
  classical
  let R := 𝓞 (CyclotomicField p ℚ)
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h1p : (1 : ℕ) ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  -- Step 1: For each 1 ≤ k < p, 1 - ζ ^ k divides x - ζ ^ k in R.
  have hdvd_sub : ∀ k ∈ Finset.Ico 1 p, 1 - ζ ^ k ∣ (x : R) - ζ ^ k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : 1 - ζ ^ k ∣ (p : R) := one_sub_zeta_pow_dvd_prime p ζ hζ k hk.1 hk.2
    have h2 : (p : R) ∣ (x : R) - 1 := by
      rcases hpx with ⟨c, hc⟩
      refine ⟨(c : R), ?_⟩
      have := congrArg (Int.cast (R := R)) hc
      push_cast at this
      exact this
    have h3 : 1 - ζ ^ k ∣ (x : R) - 1 := dvd_trans h1 h2
    have h4 : (x : R) - ζ ^ k = ((x : R) - 1) + (1 - ζ ^ k) := by ring
    rw [h4]
    exact dvd_add h3 (dvd_refl _)
  have hα_exists : ∀ k : ℕ, ∃ a : R, k ∈ Finset.Ico 1 p → (x : R) - ζ ^ k = (1 - ζ ^ k) * a := by
    intro k
    by_cases hk : k ∈ Finset.Ico 1 p
    · rcases hdvd_sub k hk with ⟨a, ha⟩
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose α hα_spec using hα_exists
  -- Step 2: Product of α k over 1 ≤ k < p equals u ^ q.
  have hprod_α : ∏ k ∈ Finset.Ico 1 p, α k = (u : R) ^ q := by
    have h1 : ∏ k ∈ Finset.Ico 1 p, ((x : R) - ζ ^ k) =
        (∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k)) * ∏ k ∈ Finset.Ico 1 p, α k := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k hk => hα_spec k hk
    rw [prod_sub_zeta_pow_eq_geom_sum p ζ hζ x, prod_one_sub_zeta_pow_eq_prime p ζ hζ] at h1
    have h2 : ∑ i ∈ Finset.range p, (x : R) ^ i = (p : R) * (u : R) ^ q := by
      have := congrArg (Int.cast (R := R)) hsum
      push_cast at this
      exact this
    rw [h2] at h1
    have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact mul_left_cancel₀ hp0 h1.symm
  -- Step 3: p is coprime to u (via geom_sum_eq_prime_mul_of_dvd).
  have hcop_pu : IsCoprime (p : ℤ) u := by
    obtain ⟨w, _, hndvd_w, _, hsum_w, _⟩ := geom_sum_eq_prime_mul_of_dvd x p hp hp2 hpx
    have hwu : w = u ^ q := by
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_left_cancel₀ hp0 (hsum_w.symm.trans hsum)
    have hndvd_u : ¬ (p : ℤ) ∣ u := by
      intro hdu
      apply hndvd_w
      rw [hwu]
      exact dvd_pow hdu hq.ne_zero
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hndvd_u
  have hcop_puq : IsCoprime (p : R) ((u : R) ^ q) := by
    have h1 : IsCoprime (p : ℤ) (u ^ q) := hcop_pu.pow_right
    simpa using h1.map (Int.castRingHom R)
  -- Step 4: Ideal.span {α 1} is coprime to Ideal.span {α k} for 2 ≤ k < p.
  have hcop_α : ∀ k ∈ (Finset.Ico 1 p).erase 1,
      IsCoprime (Ideal.span {α 1}) (Ideal.span {α k}) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_Ico] at hk
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    set I : Ideal R := Ideal.span {α 1} ⊔ Ideal.span {α k}
    have hα1_mem : α 1 ∈ I := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have hαk_mem : α k ∈ I := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have hx1_mem : (x : R) - ζ ∈ I := by
      have h := hα_spec 1 h1p
      simp only [pow_one] at h
      rw [h]
      exact I.mul_mem_left (1 - ζ) hα1_mem
    have hxk_mem : (x : R) - ζ ^ k ∈ I := by
      rw [hα_spec k (Finset.mem_Ico.mpr hk.2)]
      exact I.mul_mem_left (1 - ζ ^ k) hαk_mem
    have hdiff_mem : ζ ^ k - ζ ∈ I := by
      have h : ζ ^ k - ζ = ((x : R) - ζ) - ((x : R) - ζ ^ k) := by ring
      rw [h]
      exact I.sub_mem hx1_mem hxk_mem
    have h1sub_mem : 1 - ζ ^ (k - 1) ∈ I := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : ζ ^ k - ζ = -ζ * (1 - ζ ^ (k - 1)) := by
        conv_lhs => rw [hk1, pow_succ']
        ring
      have hζp : ζ ^ p = 1 := hζ.pow_eq_one
      have hmul : -(ζ ^ (p - 1)) * (ζ ^ k - ζ) = 1 - ζ ^ (k - 1) := by
        rw [hpow]
        have h1 : ζ ^ (p - 1) * ζ = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hζp]
        calc -(ζ ^ (p - 1)) * (-ζ * (1 - ζ ^ (k - 1)))
            = (ζ ^ (p - 1) * ζ) * (1 - ζ ^ (k - 1)) := by ring
          _ = 1 - ζ ^ (k - 1) := by rw [h1, one_mul]
      rw [← hmul]
      exact I.mul_mem_left (-(ζ ^ (p - 1))) hdiff_mem
    have hp_mem : (p : R) ∈ I := by
      rcases one_sub_zeta_pow_dvd_prime p ζ hζ (k - 1) (by omega) (by omega) with ⟨c, hc⟩
      rw [hc]
      exact I.mul_mem_right c h1sub_mem
    have huq_mem : (u : R) ^ q ∈ I := by
      rw [← hprod_α, ← Finset.mul_prod_erase _ _ h1p]
      exact I.mul_mem_right _ hα1_mem
    rcases hcop_puq with ⟨r, s, hrs⟩
    rw [← hrs]
    exact I.add_mem (I.mul_mem_left r hp_mem) (I.mul_mem_left s huq_mem)
  -- Step 5: Ideal factorization (α 1) * (B) = (u) ^ q with coprime factors.
  set B : R := ∏ k ∈ (Finset.Ico 1 p).erase 1, α k
  have hα1B : α 1 * B = (u : R) ^ q := by
    rw [← hprod_α, Finset.mul_prod_erase _ _ h1p]
  set I₁ : Ideal R := Ideal.span {α 1}
  set I₂ : Ideal R := Ideal.span {B}
  set U : Ideal R := Ideal.span {(u : R)}
  have hI_prod : I₁ * I₂ = U ^ q := by
    change Ideal.span {α 1} * Ideal.span {B} = Ideal.span {(u : R)} ^ q
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hα1B]
  have hI_cop : IsCoprime I₁ I₂ := by
    have hI₂ : I₂ = ∏ k ∈ (Finset.Ico 1 p).erase 1, Ideal.span {α k} := by
      change Ideal.span {∏ k ∈ (Finset.Ico 1 p).erase 1, α k} = _
      rw [Ideal.prod_span_singleton]
    rw [hI₂]
    exact IsCoprime.prod_right hcop_α
  -- Step 6: Extract 𝔞 with I₁ = 𝔞 ^ q via unique factorization of ideals.
  have hu_ne : (u : R) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hU_ne : U ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hu_ne
  have hUq_ne : U ^ q ≠ ⊥ := pow_ne_zero q hU_ne
  have hI₁_ne : I₁ ≠ ⊥ := by
    intro h0
    apply hUq_ne
    simp [← hI_prod, h0]
  have hI₂_ne : I₂ ≠ ⊥ := by
    intro h0
    apply hUq_ne
    simp [← hI_prod, h0]
  have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I₁ +
      UniqueFactorizationMonoid.normalizedFactors I₂ =
      q • UniqueFactorizationMonoid.normalizedFactors U := by
    rw [← UniqueFactorizationMonoid.normalizedFactors_mul hI₁_ne hI₂_ne, hI_prod,
      UniqueFactorizationMonoid.normalizedFactors_pow]
  have hdisj : ∀ P, P ∈ UniqueFactorizationMonoid.normalizedFactors I₁ →
      P ∉ UniqueFactorizationMonoid.normalizedFactors I₂ := by
    intro P hP1 hP2
    have hP_irr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP1
    have hd1 : P ∣ I₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP1
    have hd2 : P ∣ I₂ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP2
    have hle1 : I₁ ≤ P := Ideal.dvd_iff_le.mp hd1
    have hle2 : I₂ ≤ P := Ideal.dvd_iff_le.mp hd2
    have htop : (⊤ : Ideal R) ≤ P := by
      rw [← Ideal.isCoprime_iff_sup_eq.mp hI_cop]
      exact sup_le hle1 hle2
    have hP_top : P = ⊤ := top_le_iff.mp htop
    exact hP_irr.not_isUnit (by rw [hP_top, ← Ideal.one_eq_top]; exact isUnit_one)
  let S : Multiset (Ideal R) :=
    (UniqueFactorizationMonoid.normalizedFactors U).filter
      (· ∈ UniqueFactorizationMonoid.normalizedFactors I₁)
  have hnf_I₁ : UniqueFactorizationMonoid.normalizedFactors I₁ = q • S := by
    ext P
    rw [Multiset.count_nsmul, Multiset.count_filter]
    by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I₁
    · simp only [hP, ↓reduceIte]
      have hcnt2 : (UniqueFactorizationMonoid.normalizedFactors I₂).count P = 0 :=
        Multiset.count_eq_zero.mpr (hdisj P hP)
      have := congrArg (Multiset.count P) hnf_eq
      rw [Multiset.count_add, hcnt2, add_zero, Multiset.count_nsmul] at this
      exact this
    · simp only [hP, ↓reduceIte, mul_zero]
      exact Multiset.count_eq_zero.mpr hP
  refine ⟨S.prod, ?_, ?_⟩
  · have hI₁_eq : I₁ = S.prod ^ q := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI₁_ne, hnf_I₁, Multiset.prod_nsmul]
    have h1 := hα_spec 1 h1p
    simp only [pow_one] at h1
    rw [h1, ← Ideal.span_singleton_mul_span_singleton]
    exact congrArg (Ideal.span {1 - ζ} * ·) hI₁_eq
  · have hI₁_eq : I₁ = S.prod ^ q := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI₁_ne, hnf_I₁, Multiset.prod_nsmul]
    have hcop_uq : IsCoprime (u : R) (q : R) := by
      simpa using hcop_qu.symm.map (Int.castRingHom R)
    have hcop_Uq : IsCoprime U (Ideal.span {(q : R)}) :=
      (Ideal.isCoprime_span_singleton_iff (u : R) (q : R)).mpr hcop_uq
    have hcop_Uqq : IsCoprime (U ^ q) (Ideal.span {(q : R)}) := hcop_Uq.pow_left
    rw [← hI_prod, hI₁_eq] at hcop_Uqq
    have hcop_Sq : IsCoprime (S.prod ^ q) (Ideal.span {(q : R)}) :=
      IsCoprime.of_mul_left_left hcop_Uqq
    have hq_pow : S.prod ^ q = S.prod * S.prod ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq.one_lt.le]
    rw [hq_pow] at hcop_Sq
    exact IsCoprime.of_mul_left_left hcop_Sq

/-! ### Section 7: Euler-Fermat Congruence Mod `q ^ 2` and Cyclotomic Unit Ratios -/

/-- For distinct odd primes `p` and `q`, `2 * p ∣ q ^ (p - 1) - 1`. -/
lemma two_mul_prime_dvd_pow_sub_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p) :
    2 * p ∣ q ^ (p - 1) - 1 := by
  have hcop : Nat.Coprime 2 p :=
    Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have h2 : 2 ∣ q ^ (p - 1) - 1 := by
    rcases (hq.odd_of_ne_two (by omega)).pow (n := p - 1) with ⟨k, hk⟩
    rw [hk, Nat.add_sub_cancel]
    exact dvd_mul_right 2 k
  have hp_dvd : p ∣ q ^ (p - 1) - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hndvd : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
    have hq0 : (q : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hflt : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    simp [hflt]
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hp_dvd

/-- Euler-Fermat congruence modulo `q ^ 2` in `𝓞 (CyclotomicField p ℚ)`:
for any prime `q ≠ p` and `γ ∈ 𝓞 K` coprime to `q`,
`(γ ^ q) ^ (q ^ (p - 1) - 1) - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)}`. -/
lemma pow_q_pow_sub_one_modEq_one_sq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hqp : q ≠ p)
    (γ : 𝓞 (CyclotomicField p ℚ))
    (hcop : IsCoprime (Ideal.span {γ}) (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))})) :
    (γ ^ q) ^ (q ^ (p - 1) - 1) - 1 ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  let K := CyclotomicField p ℚ
  let R := 𝓞 K
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨ζ, hζ⟩ := exists_zeta_ringOfIntegers p
  -- Step 1: Express γ as a polynomial in ζ with integer coefficients
  have hζK : IsPrimitiveRoot (ζ : K) p := by
    simpa using hζ.map_of_injective (f := algebraMap R K) (IsFractionRing.injective R K)
  have hisInt : IsIntegralClosure (Algebra.adjoin ℤ ({(ζ : K)} : Set K)) ℤ K :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hζK
  have hγ_mem : (γ : K) ∈ Algebra.adjoin ℤ ({(ζ : K)} : Set K) := by
    have h1 : IsIntegral ℤ (γ : K) := γ.2
    obtain ⟨⟨x, hx⟩, hxEq⟩ := (IsIntegralClosure.isIntegral_iff
      (R := ℤ) (A := Algebra.adjoin ℤ ({(ζ : K)} : Set K)) (B := K)).mp h1
    simpa [← hxEq] using hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hγ_mem
  obtain ⟨f, hf⟩ := hγ_mem
  have hγ_eq : Polynomial.aeval ζ f = γ := by
    apply Subtype.ext
    have hmap : ∀ g : Polynomial ℤ,
        ((Polynomial.aeval ζ g : R) : K) = Polynomial.aeval (ζ : K) g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, eq_intCast]
        push_cast
        rfl
    exact (hmap f).trans hf
  -- Step 2: Construct Frobenius endomorphism F : R/(q) →+* R/(q)
  let I : Ideal R := Ideal.span {(q : R)}
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  have hqS : (q : S) = 0 := by
    have : π (q : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simpa [map_natCast] using this
  have hnot_dvd_fac : ∀ n : ℕ, n < q → ¬ q ∣ n.factorial := by
    intro n
    induction n with
    | zero =>
      intro _ hdvd
      exact hq.not_dvd_one hdvd
    | succ n ih =>
      intro hlt hdvd
      rw [Nat.factorial_succ] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have := Nat.le_of_dvd (Nat.succ_pos n) h1
        omega
      · exact ih (by omega) h2
  have hdvd_choose : ∀ k : ℕ, 0 < k → k < q → q ∣ q.choose k := by
    intro k hk0 hkq
    have hfac := Nat.choose_mul_factorial_mul_factorial hkq.le
    have hqfac : q ∣ q.factorial := Nat.dvd_factorial hq.pos le_rfl
    rw [← hfac] at hqfac
    rcases hq.dvd_mul.mp hqfac with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h1a | h1b
      · exact h1a
      · exact (hnot_dvd_fac k hkq h1b).elim
    · exact (hnot_dvd_fac (q - k) (by omega) h2).elim
  let F : S →+* S :=
    { toFun := fun x => x ^ q
      map_one' := one_pow q
      map_mul' := fun x y => mul_pow x y q
      map_zero' := zero_pow hq.ne_zero
      map_add' := fun x y => by
        rw [add_pow, Finset.sum_range_succ]
        have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.one_le).symm
        conv_lhs =>
          arg 1
          rw [hq1, Finset.sum_range_succ']
        have hmid : ∑ m ∈ Finset.range (q - 1),
            x ^ (m + 1) * y ^ (q - (m + 1)) * (q.choose (m + 1) : S) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hm1 : 0 < m + 1 := Nat.succ_pos m
          have hm2 : m + 1 < q := by
            rw [Finset.mem_range] at hm
            omega
          obtain ⟨c, hc⟩ := hdvd_choose (m + 1) hm1 hm2
          have hch : (q.choose (m + 1) : S) = 0 := by
            rw [hc, Nat.cast_mul, hqS, zero_mul]
          rw [hch, mul_zero]
        have hmid' : ∑ m ∈ Finset.range (q - 1),
            x ^ (m + 1) * y ^ (q - 1 + 1 - (m + 1)) * ((q - 1 + 1).choose (m + 1) : S) = 0 := by
          simpa [← hq1] using hmid
        rw [hmid', zero_add]
        simp [← hq1, add_comm] }
  -- Step 3: Iterate F (p - 1) times
  have hFpow : ∀ n : ℕ, ∃ φ : S →+* S, ∀ x : S, φ x = x ^ (q ^ n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨RingHom.id S, fun x => by simp⟩
    | succ n ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨F.comp φ, fun x => ?_⟩
      simp [F, hφ, pow_succ, pow_mul]
  obtain ⟨Φ, hΦ⟩ := hFpow (p - 1)
  -- Step 4: Φ fixes π ζ because q ^ (p - 1) ≡ 1 [MOD p]
  have hq_mod : q ^ (p - 1) ≡ 1 [MOD p] := by
    have hcop_qp : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr fun hdvd =>
      hqp ((hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
    exact Nat.ModEq.pow_card_sub_one_eq_one hp hcop_qp
  have hζ_pow : ζ ^ (q ^ (p - 1)) = ζ := by
    have hge : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.pos
    have hdvd : p ∣ q ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hge).mp hq_mod.symm
    obtain ⟨k, hk⟩ := hdvd
    have hEq : q ^ (p - 1) = p * k + 1 := by omega
    rw [hEq, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, pow_one]
  have hΦ_ζ : Φ (π ζ) = π ζ := by
    rw [hΦ, ← map_pow, hζ_pow]
  -- Step 5: Φ fixes π γ
  have hΦ_γ : Φ (π γ) = π γ := by
    rw [← hγ_eq]
    have h1 : ∀ g : Polynomial ℤ, Φ (π (Polynomial.aeval ζ g)) = π (Polynomial.aeval ζ g) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add g₁ g₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast, map_pow, hΦ_ζ]
    exact h1 f
  -- Step 6: Deduce (π γ) ^ (q ^ (p - 1) - 1) = 1 using coprimality
  have hunit : ∃ u : S, π γ * u = 1 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
    rw [Ideal.mem_span_singleton] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    refine ⟨π u, ?_⟩
    have h1 : π (γ * u + (q : R) * v) = π 1 := congrArg π hab
    simp only [map_add, map_mul, map_natCast, map_one, hqS, zero_mul, add_zero] at h1
    exact h1
  obtain ⟨u, hu⟩ := hunit
  have hpow_one : (π γ) ^ (q ^ (p - 1) - 1) = 1 := by
    have hge : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.pos
    have hmul : (π γ) ^ (q ^ (p - 1) - 1) * π γ = π γ := by
      rw [← pow_succ, Nat.sub_add_cancel hge, ← hΦ, hΦ_γ]
    calc (π γ) ^ (q ^ (p - 1) - 1)
        = (π γ) ^ (q ^ (p - 1) - 1) * (π γ * u) := by rw [hu, mul_one]
      _ = ((π γ) ^ (q ^ (p - 1) - 1) * π γ) * u := by rw [mul_assoc]
      _ = π γ * u := by rw [hmul]
      _ = 1 := hu
  -- Step 7: Lift γ ^ (q ^ (p - 1) - 1) ≡ 1 [mod q] to q-th power mod q^2
  have hmem_q : γ ^ (q ^ (p - 1) - 1) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (γ ^ (q ^ (p - 1) - 1) - 1) = 0
    rw [map_sub, map_pow, map_one, hpow_one, sub_self]
  rw [Ideal.mem_span_singleton] at hmem_q
  obtain ⟨t, ht⟩ := hmem_q
  have hγ_pow : γ ^ (q ^ (p - 1) - 1) = (q : R) * t + 1 := by
    have := eq_add_of_sub_eq' ht
    rwa [add_comm] at this
  rw [Ideal.mem_span_singleton]
  have hcast : ((q : ℤ) ^ 2 : R) = (q : R) ^ 2 := by push_cast; rfl
  rw [hcast]
  have hpow_swap : (γ ^ q) ^ (q ^ (p - 1) - 1) = (γ ^ (q ^ (p - 1) - 1)) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow_swap, hγ_pow]
  -- Show (q : R) ^ 2 ∣ ((q : R) * t + 1) ^ q - 1
  rw [add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k _
  cases k with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
    refine ⟨t, ?_⟩
    ring
  | succ m =>
    have hpow2 : (q : R) ^ 2 ∣ ((q : R) * t) ^ (m + 2) := by
      rw [mul_pow, show m + 2 = 2 + m by omega, pow_add]
      exact ⟨(q : R) ^ m * t ^ (2 + m), by ring⟩
    exact dvd_mul_of_dvd_left hpow2 _

/-- For an odd prime `p`, complex conjugation `σ (-1)` sends any unit `ε` of `𝓞 K` to a
root-of-unity multiple of `ε`: specifically, for any odd prime `q ≠ p`,
`ε ^ (q ^ (p - 1) - 1) = (σ (-1) ε) ^ (q ^ (p - 1) - 1)`. -/
lemma unit_pow_eq_conj_pow (p q : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqp : q ≠ p)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (hσ : ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val)
    (ε : (𝓞 (CyclotomicField p ℚ))ˣ) :
    (ε : 𝓞 (CyclotomicField p ℚ)) ^ (q ^ (p - 1) - 1) =
      (σ (-1) (ε : 𝓞 (CyclotomicField p ℚ))) ^ (q ^ (p - 1) - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hp0 : 0 < p := hp.pos
  have hinj : Function.Injective
      (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) :=
    IsFractionRing.injective (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
  have hζK : IsPrimitiveRoot
      (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ζ) p :=
    hζ.map_of_injective hinj
  let τ : CyclotomicField p ℚ →+* CyclotomicField p ℚ :=
    IsFractionRing.lift
      (g := (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)).comp
        (σ (-1)).toRingHom)
      (hinj.comp (σ (-1)).injective)
  have hτ_map : ∀ x : 𝓞 (CyclotomicField p ℚ),
      τ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) x) =
        algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (σ (-1) x) :=
    fun x => IsFractionRing.lift_algebraMap _ x
  have hconj : ∀ (φ : CyclotomicField p ℚ →+* ℂ) (x : 𝓞 (CyclotomicField p ℚ)),
      φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) (σ (-1) x)) =
        starRingEnd ℂ (φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) x)) := by
    intro φ x
    rw [← hτ_map x]
    have htop : Algebra.adjoin ℚ
        ({algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ζ} :
          Set (CyclotomicField p ℚ)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζK
    have heq : (φ.comp τ).toRatAlgHom = ((starRingEnd ℂ).comp φ).toRatAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top htop
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      simp only [RingHom.toRatAlgHom_apply, RingHom.comp_apply, hτ_map, hσ]
      have hval : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
        rw [Units.val_neg, Units.val_one]
        have h : ∀ n : ℕ, 0 < n → (-1 : ZMod n).val = n - 1 := by
          rintro (_ | m) hm
          · omega
          · exact ZMod.val_neg_one m
        exact h p hp0
      rw [hval, map_pow, map_pow]
      set z : ℂ := φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ζ)
      have hz_pow : z ^ p = 1 := by
        rw [← map_pow, hζK.pow_eq_one, map_one]
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hz_pow
        exact zero_ne_one hz_pow
      have hz_norm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ p = 1 := by rw [← norm_pow, hz_pow, norm_one]
        have hnn : 0 ≤ ‖z‖ := norm_nonneg z
        rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
        · exfalso
          have := pow_lt_pow_left₀ hlt hnn hp.ne_zero
          rw [one_pow] at this
          linarith
        · exact heq
        · exfalso
          have := pow_lt_pow_left₀ hgt zero_le_one hp.ne_zero
          rw [one_pow] at this
          linarith
      have hmul1 : z ^ (p - 1) * z = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hp0, hz_pow]
      have hmul2 : starRingEnd ℂ z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, one_pow,
          Complex.ofReal_one]
      exact mul_right_cancel₀ hz_ne (hmul1.trans hmul2.symm)
    exact DFunLike.congr_fun heq (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) x)
  let ε' : (𝓞 (CyclotomicField p ℚ))ˣ := Units.map (σ (-1)).toRingHom.toMonoidHom ε
  let η : (𝓞 (CyclotomicField p ℚ))ˣ := ε * ε'⁻¹
  have hη_mem : η ∈ NumberField.Units.torsion (CyclotomicField p ℚ) := by
    rw [NumberField.Units.mem_torsion]
    intro w
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    set φ : CyclotomicField p ℚ →+* ℂ := w.embedding
    have hmul : (η : 𝓞 (CyclotomicField p ℚ)) * (ε' : 𝓞 (CyclotomicField p ℚ)) =
        (ε : 𝓞 (CyclotomicField p ℚ)) := by
      change ((η * ε' : (𝓞 (CyclotomicField p ℚ))ˣ) : 𝓞 (CyclotomicField p ℚ)) = ε
      simp [η]
    have hnorm_mul :
        ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) η)‖ *
          ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ε')‖ =
        ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ε)‖ := by
      rw [← norm_mul, ← map_mul, ← map_mul, hmul]
    have hε'_val : (ε' : 𝓞 (CyclotomicField p ℚ)) = σ (-1) (ε : 𝓞 (CyclotomicField p ℚ)) := rfl
    have hnorm_eq :
        ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ε')‖ =
        ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ε)‖ := by
      rw [hε'_val, hconj φ (ε : 𝓞 (CyclotomicField p ℚ)), Complex.norm_conj]
    have hε_ne :
        ‖φ (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ε)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      have h1 : (ε : 𝓞 (CyclotomicField p ℚ)) ≠ 0 := Units.ne_zero ε
      have h2 : algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
          (ε : 𝓞 (CyclotomicField p ℚ)) ≠ 0 := by
        intro h0
        exact h1 (hinj (h0.trans (map_zero _).symm))
      exact (map_ne_zero φ).mpr h2
    rw [hnorm_eq] at hnorm_mul
    exact mul_right_cancel₀ hε_ne (hnorm_mul.trans (one_mul _).symm)
  have hη_pow_ord : η ^ NumberField.Units.torsionOrder (CyclotomicField p ℚ) = 1 :=
    NumberField.Units.pow_torsionOrder_eq_one (CyclotomicField p ℚ) hη_mem
  have hord : NumberField.Units.torsionOrder (CyclotomicField p ℚ) = 2 * p := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p) (K := CyclotomicField p ℚ)]
    have hnot_even : ¬ Even p := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega))
    simp [hnot_even]
  rw [hord] at hη_pow_ord
  obtain ⟨k, hk⟩ := two_mul_prime_dvd_pow_sub_one p q hp hq hp3 hq3 hqp
  have hη_pow : η ^ (q ^ (p - 1) - 1) = 1 := by
    rw [hk, pow_mul, hη_pow_ord, one_pow]
  have hunit_eq : ε ^ (q ^ (p - 1) - 1) = ε' ^ (q ^ (p - 1) - 1) := by
    have : (ε * ε'⁻¹) ^ (q ^ (p - 1) - 1) = 1 := hη_pow
    rw [mul_pow, inv_pow] at this
    exact mul_inv_eq_one.mp this
  have hcoe := congrArg (fun u : (𝓞 (CyclotomicField p ℚ))ˣ => (u : 𝓞 (CyclotomicField p ℚ)))
    hunit_eq
  simpa [ε'] using hcoe

/-- Integral basis divisibility criterion: if `∑ a : (ZMod p)ˣ, (c a : 𝓞 K) * ζ ^ a.val.val` lies
in `Ideal.span {(q : 𝓞 K)}`, then all coefficients `c a` are congruent modulo `q`. -/
lemma coeff_modEq_of_sum_zeta_pow_mem_span (p q : ℕ) [Fact p.Prime] (_hq : q.Prime)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (c : (ZMod p)ˣ → ℤ)
    (hmem : ∑ a : (ZMod p)ˣ, (c a : 𝓞 (CyclotomicField p ℚ)) * ζ ^ a.val.val ∈
      Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}) :
    ∀ a b : (ZMod p)ˣ, c a ≡ c b [ZMOD (q : ℤ)] := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hζ_K : IsPrimitiveRoot
      (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) ζ) p :=
    hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
  let pb : PowerBasis ℤ (𝓞 (CyclotomicField p ℚ)) := hζ_K.integralPowerBasis
  have hgen : pb.gen = ζ :=
    Subtype.ext (by dsimp [pb]; rw [IsPrimitiveRoot.integralPowerBasis_gen]; rfl)
  have hdim : pb.dim = p - 1 := by
    dsimp [pb]
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp]
  have hsum_zero : ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
    have hmul : (ζ - 1) * ∑ i ∈ Finset.range p, ζ ^ i = 0 := by
      rw [mul_comm, geom_sum_mul, hζ.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
  have hpow_pred : ζ ^ (p - 1) = - ∑ i : Fin pb.dim, pb.basis i := by
    have h1 : ∑ i ∈ Finset.range (p - 1), ζ ^ i + ζ ^ (p - 1) = 0 := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      rw [← Finset.sum_range_succ, hp1]
      exact hsum_zero
    have h2 : ∑ i : Fin pb.dim, pb.basis i = ∑ i ∈ Finset.range (p - 1), ζ ^ i := by
      rw [← hdim, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pb.basis_eq_pow, hgen]
    rw [h2]
    exact eq_neg_of_add_eq_zero_right h1
  have hcoord_lt : ∀ (k : ℕ) (hk : k < pb.dim) (j : Fin pb.dim),
      pb.basis.coord j (ζ ^ k) = if k = j.val then 1 else 0 := by
    intro k hk j
    have hzk : ζ ^ k = pb.basis ⟨k, hk⟩ := by
      rw [pb.basis_eq_pow, hgen]
    rw [hzk, Module.Basis.coord_apply, pb.basis.repr_self, Finsupp.single_apply]
    by_cases hkj : k = j.val
    · subst hkj
      simp
    · have hne : (⟨k, hk⟩ : Fin pb.dim) ≠ j := fun h => hkj (congrArg Fin.val h)
      simp [hne, hkj]
  have hcoord_pred : ∀ j : Fin pb.dim, pb.basis.coord j (ζ ^ (p - 1)) = -1 := by
    intro j
    rw [hpow_pred, map_neg, map_sum]
    have hsum1 : ∑ i : Fin pb.dim, pb.basis.coord j (pb.basis i) = 1 := by
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum1]
  rcases Ideal.mem_span_singleton.mp hmem with ⟨w, hw⟩
  have hdiv : ∀ j : Fin pb.dim,
      (q : ℤ) ∣ ∑ a : (ZMod p)ˣ, c a * pb.basis.coord j (ζ ^ a.val.val) := by
    intro j
    have hS : ∑ a : (ZMod p)ˣ, (c a : 𝓞 (CyclotomicField p ℚ)) * ζ ^ a.val.val =
        ∑ a : (ZMod p)ˣ, c a • ζ ^ a.val.val :=
      Finset.sum_congr rfl fun a _ => (zsmul_eq_mul _ _).symm
    have hqw : (q : 𝓞 (CyclotomicField p ℚ)) * w = (q : ℤ) • w := by
      rw [zsmul_eq_mul, Int.cast_natCast]
    have hcoord_eq := congrArg (pb.basis.coord j) (hS.symm.trans (hw.trans hqw))
    simp only [map_sum, map_zsmul, smul_eq_mul] at hcoord_eq
    exact ⟨pb.basis.coord j w, hcoord_eq⟩
  have hval_neg_one : ((-1 : (ZMod p)ˣ).val).val = p - 1 := by
    rw [Units.val_neg, Units.val_one]
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      have h0 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hp1, ZMod.natCast_self]
      rw [Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [← hcast, ZMod.val_natCast_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
  have hval_lt : ∀ x : (ZMod p)ˣ, x ≠ -1 → x.val.val < pb.dim := by
    intro x hx
    rw [hdim]
    have hlt : x.val.val < p := ZMod.val_lt x.val
    have hne : x.val.val ≠ p - 1 := by
      intro heq
      apply hx
      apply Units.ext
      apply ZMod.val_injective p
      rw [heq, hval_neg_one]
    omega
  have hca : ∀ a : (ZMod p)ˣ, c a ≡ c (-1) [ZMOD (q : ℤ)] := by
    intro a
    by_cases ha : a = -1
    · rw [ha]
    · set j : Fin pb.dim := ⟨a.val.val, hval_lt a ha⟩
      have hsum_eq : ∑ x : (ZMod p)ˣ, c x * pb.basis.coord j (ζ ^ x.val.val) =
          c a - c (-1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hmem_neg : (-1 : (ZMod p)ˣ) ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_neg]
        have hterm_a : c a * pb.basis.coord j (ζ ^ a.val.val) = c a := by
          rw [hcoord_lt a.val.val (hval_lt a ha) j]
          simp [j]
        have hterm_neg : c (-1) * pb.basis.coord j (ζ ^ ((-1 : (ZMod p)ˣ).val).val) = -c (-1) := by
          rw [hval_neg_one, hcoord_pred j]
          ring
        have hrest : ∑ x ∈ (Finset.univ.erase a).erase (-1),
            c x * pb.basis.coord j (ζ ^ x.val.val) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx_neg : x ≠ -1 := (Finset.mem_erase.mp hx).1
          have hx_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [hcoord_lt x.val.val (hval_lt x hx_neg) j]
          have hne_val : x.val.val ≠ j.val := by
            intro heq
            apply hx_a
            apply Units.ext
            exact ZMod.val_injective p heq
          simp [hne_val]
        rw [hterm_a, hterm_neg, hrest]
        ring
      have hdvd : (q : ℤ) ∣ c a - c (-1) := hsum_eq ▸ hdiv j
      exact (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd))
  intro a b
  exact (hca a).trans (hca b).symm

/-! ### Section 8: Galois Annihilators, Stickelberger Element `θ₂`,
    and Double Wieferich Criterion -/

/-- Action of a nonnegative group-ring element `θ : (ZMod p)ˣ → ℕ` on an ideal `𝔞` of
`𝓞 (CyclotomicField p ℚ)`: `∏ a, (𝔞.map (σ a)) ^ (θ a)`. -/
noncomputable def idealGalPow (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (𝔞 : Ideal (𝓞 (CyclotomicField p ℚ))) :
    Ideal (𝓞 (CyclotomicField p ℚ)) :=
  ∏ a : (ZMod p)ˣ, (𝔞.map (σ a : 𝓞 (CyclotomicField p ℚ) →+* 𝓞 (CyclotomicField p ℚ))) ^ (θ a)

/-- Action of a nonnegative group-ring element `θ : (ZMod p)ˣ → ℕ` on an element `α` of
`𝓞 (CyclotomicField p ℚ)`: `∏ a, (σ a α) ^ (θ a)`. -/
noncomputable def elemGalPow (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (α : 𝓞 (CyclotomicField p ℚ)) :
    𝓞 (CyclotomicField p ℚ) :=
  ∏ a : (ZMod p)ˣ, (σ a α) ^ (θ a)

lemma idealGalPow_span (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (α : 𝓞 (CyclotomicField p ℚ)) :
    idealGalPow p σ θ (Ideal.span {α}) = Ideal.span {elemGalPow p σ θ α} := by
  simp only [idealGalPow, elemGalPow, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, Ideal.prod_span_singleton, RingEquiv.coe_toRingHom]

lemma idealGalPow_mul (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (𝔞 𝔟 : Ideal (𝓞 (CyclotomicField p ℚ))) :
    idealGalPow p σ θ (𝔞 * 𝔟) = idealGalPow p σ θ 𝔞 * idealGalPow p σ θ 𝔟 := by
  simp only [idealGalPow, Ideal.map_mul, mul_pow, Finset.prod_mul_distrib]

lemma idealGalPow_pow (p : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (𝔞 : Ideal (𝓞 (CyclotomicField p ℚ))) (n : ℕ) :
    idealGalPow p σ θ (𝔞 ^ n) = (idealGalPow p σ θ 𝔞) ^ n := by
  unfold idealGalPow
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Ideal.map_pow, pow_right_comm]

lemma isCoprime_idealGalPow_span_nat (p q : ℕ) [NeZero p]
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (θ : (ZMod p)ˣ → ℕ) (𝔞 : Ideal (𝓞 (CyclotomicField p ℚ)))
    (hcop : IsCoprime 𝔞 (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))})) :
    IsCoprime (idealGalPow p σ θ 𝔞) (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}) := by
  unfold idealGalPow
  refine IsCoprime.prod_left fun a _ => IsCoprime.pow_left ?_
  rw [Ideal.isCoprime_iff_exists] at hcop ⊢
  rcases hcop with ⟨x, hx, y, hy, hxy⟩
  refine ⟨σ a x, Ideal.mem_map_of_mem _ hx, σ a y, ?_, ?_⟩
  · have hy' : σ a y ∈ Ideal.map (σ a : 𝓞 (CyclotomicField p ℚ) →+* 𝓞 (CyclotomicField p ℚ))
        (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}) := Ideal.mem_map_of_mem _ hy
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hy'
  · rw [← map_add, hxy, map_one]

/-- Linearized expansion of `(elemGalPow p σ θ (x - ζ)) ^ N` modulo `q ^ 2` when `q ∣ x` and
`2 * p ∣ N`. -/
lemma elemGalPow_sub_zeta_pow_modEq (p q N : ℕ) [Fact p.Prime]
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (hσ : ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val)
    (θ : (ZMod p)ˣ → ℕ) (x : ℤ) (hqx : (q : ℤ) ∣ x) (hN : 2 * p ∣ N) :
    (elemGalPow p σ θ ((x : 𝓞 (CyclotomicField p ℚ)) - ζ)) ^ N -
      (1 - (N : 𝓞 (CyclotomicField p ℚ)) * (x : 𝓞 (CyclotomicField p ℚ)) *
        ∑ a : (ZMod p)ˣ, (θ a : 𝓞 (CyclotomicField p ℚ)) * ζ ^ (-a).val.val) ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 (CyclotomicField p ℚ))} := by
  let R := 𝓞 (CyclotomicField p ℚ)
  let I : Ideal R := Ideal.span {((q : ℤ) ^ 2 : R)}
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change π ((elemGalPow p σ θ ((x : R) - ζ)) ^ N -
    (1 - (N : R) * (x : R) * ∑ a : (ZMod p)ˣ, (θ a : R) * ζ ^ (-a).val.val)) = 0
  rw [map_sub, sub_eq_zero]
  have hX2 : π (x : R) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨k, rfl⟩ := hqx
    refine ⟨(k : R) ^ 2, ?_⟩
    push_cast
    ring
  have hpow_lin : ∀ (r : S) (m : ℕ), (1 - π (x : R) * r) ^ m = 1 - (m : S) * (π (x : R) * r) := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      calc (1 - (m : S) * (π (x : R) * r)) * (1 - π (x : R) * r)
          = 1 - ((m : S) + 1) * (π (x : R) * r) + (m : S) * r ^ 2 * π (x : R) ^ 2 := by ring
        _ = 1 - ((m : S) + 1) * (π (x : R) * r) := by rw [hX2, mul_zero, add_zero]
  have hprod_lin : ∀ (s : Finset (ZMod p)ˣ) (f : (ZMod p)ˣ → S),
      ∏ a ∈ s, (1 - π (x : R) * f a) = 1 - π (x : R) * ∑ a ∈ s, f a := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      calc (1 - π (x : R) * f a) * (1 - π (x : R) * ∑ b ∈ s, f b)
          = 1 - π (x : R) * (f a + ∑ b ∈ s, f b) + f a * (∑ b ∈ s, f b) * π (x : R) ^ 2 := by ring
        _ = 1 - π (x : R) * (f a + ∑ b ∈ s, f b) := by rw [hX2, mul_zero, add_zero]
  have h2N : Even N := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 p) hN)
  have hpN : p ∣ N := dvd_trans (dvd_mul_left p 2) hN
  have hterm : ∀ a : (ZMod p)ˣ,
      ((σ a ((x : R) - ζ)) ^ θ a) ^ N = (1 - (x : R) * ζ ^ (-a).val.val) ^ (N * θ a) := by
    intro a
    rw [← pow_mul, mul_comm (θ a) N, map_sub, map_intCast, hσ a]
    have hmul1 : ζ ^ a.val.val * ζ ^ (-a).val.val = 1 := by
      rw [← pow_add]
      refine (hζ.pow_eq_one_iff_dvd _).mpr ?_
      rw [← ZMod.natCast_eq_zero_iff]
      simp
    have hfac : (x : R) - ζ ^ a.val.val = (-ζ ^ a.val.val) * (1 - (x : R) * ζ ^ (-a).val.val) := by
      linear_combination -(x : R) * hmul1
    rw [hfac, mul_pow, pow_mul]
    have hunit : (-ζ ^ a.val.val) ^ N = 1 := by
      rw [h2N.neg_pow, ← pow_mul]
      exact (hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right hpN _)
    rw [hunit, one_pow, one_mul]
  change π ((∏ a : (ZMod p)ˣ, (σ a ((x : R) - ζ)) ^ θ a) ^ N) = _
  rw [← Finset.prod_pow, map_prod]
  have h1 : ∏ a : (ZMod p)ˣ, π (((σ a ((x : R) - ζ)) ^ θ a) ^ N) =
      ∏ a : (ZMod p)ˣ, (1 - π (x : R) * ((N : S) * ((θ a : S) * π (ζ ^ (-a).val.val)))) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hterm a, map_pow, map_sub, map_one, map_mul, hpow_lin, Nat.cast_mul]
    ring
  rw [h1, hprod_lin]
  simp only [map_sub, map_one, map_mul, map_natCast, map_sum]
  rw [← Finset.mul_sum]
  ring

/-- **General Galois-Annihilator Criterion for `q ^ 2 ∣ x`**:
if `∑ i < p, x ^ i = p * u ^ q` with `p ∣ x - 1`, `q ∣ x`, `IsCoprime (q : ℤ) u`, and there
exists `θ : (ZMod p)ˣ → ℕ` such that:
1. `idealGalPow p σ θ 𝔞` is principal for the ideal `𝔞` with `(x - ζ) = (1 - ζ) * 𝔞 ^ q`, and
2. the antisymmetric coefficients `a ↦ (θ a : ℤ) - (θ (-a) : ℤ)` are not all congruent modulo `q`,
then `q ^ 2 ∣ x`. -/
theorem sq_dvd_x_of_galois_annihilator (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (hσ : ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val)
    (x u : ℤ) (hpx : (p : ℤ) ∣ x - 1) (_hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q)
    (_hcop_qu : IsCoprime (q : ℤ) u) (hqx : (q : ℤ) ∣ x)
    (𝔞 : Ideal (𝓞 (CyclotomicField p ℚ)))
    (h𝔞 : Ideal.span {((x : 𝓞 (CyclotomicField p ℚ)) - ζ)} = Ideal.span {(1 - ζ)} * 𝔞 ^ q)
    (h𝔞_cop : IsCoprime 𝔞 (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}))
    (θ : (ZMod p)ˣ → ℕ)
    (hprinc : (idealGalPow p σ θ 𝔞).IsPrincipal)
    (hnonconst : ∃ a b : (ZMod p)ˣ,
      ¬ ((θ a : ℤ) - (θ (-a) : ℤ) ≡ (θ b : ℤ) - (θ (-b) : ℤ) [ZMOD (q : ℤ)])) :
    (q : ℤ) ^ 2 ∣ x := by
  set K := CyclotomicField p ℚ
  set N := q ^ (p - 1) - 1
  have hN : 2 * p ∣ N := two_mul_prime_dvd_pow_sub_one p q hp.out hq.out hp3 hq3 hqp
  obtain ⟨γ, hγ⟩ := hprinc
  have hγ_eq : idealGalPow p σ θ 𝔞 = Ideal.span {γ} := hγ
  have hγ_cop : IsCoprime (Ideal.span {γ}) (Ideal.span {(q : 𝓞 K)}) := by
    rw [← hγ_eq]
    exact isCoprime_idealGalPow_span_nat p q σ θ 𝔞 h𝔞_cop
  set A : 𝓞 K := elemGalPow p σ θ ((x : 𝓞 K) - ζ)
  set B : 𝓞 K := elemGalPow p σ θ (1 - ζ)
  have hspan : Ideal.span {A} = Ideal.span {B * γ ^ q} := by
    have h1 := congrArg (idealGalPow p σ θ) h𝔞
    rw [idealGalPow_span, idealGalPow_mul, idealGalPow_span, idealGalPow_pow, hγ_eq,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton] at h1
    exact h1
  obtain ⟨ε, hε⟩ := (Ideal.span_singleton_eq_span_singleton.mp hspan).symm
  have hA_eq : A = (ε : 𝓞 K) * B * γ ^ q := by
    rw [← hε]; ring
  have hmap_sq : ∀ z ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)},
      σ (-1) z ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} := by
    intro z hz
    rw [Ideal.mem_span_singleton] at hz ⊢
    obtain ⟨r, rfl⟩ := hz
    exact ⟨σ (-1) r, by simp [map_mul, map_pow, map_natCast]⟩
  have hB_pow : (σ (-1) B) ^ N = B ^ N := by
    have h2N : 2 ∣ N := dvd_trans (dvd_mul_right 2 p) hN
    have hpN : p ∣ N := dvd_trans (dvd_mul_left p 2) hN
    have hevenN : Even N := even_iff_two_dvd.mpr h2N
    change (σ (-1) (∏ a : (ZMod p)ˣ, (σ a (1 - ζ)) ^ θ a)) ^ N =
      (∏ a : (ZMod p)ˣ, (σ a (1 - ζ)) ^ θ a) ^ N
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, ← pow_mul, ← pow_mul, mul_comm (θ a) N, pow_mul, pow_mul]
    congr 1
    have hmul_one : σ (-1) (σ a ζ) * σ a ζ = 1 := by
      have h1 : σ (-1) (σ a ζ) = σ (-a) ζ := by
        change (σ (-1) * σ a) ζ = σ (-a) ζ
        rw [← map_mul, neg_one_mul]
      rw [h1, hσ (-a), hσ a, ← pow_add]
      refine (hζ.pow_eq_one_iff_dvd _).mpr ?_
      rw [← ZMod.natCast_eq_zero_iff]
      simp
    have hsub : σ (-1) (σ a (1 - ζ)) = -(σ (-1) (σ a ζ)) * σ a (1 - ζ) := by
      simp only [map_sub, map_one]
      linear_combination -hmul_one
    rw [hsub, mul_pow, hevenN.neg_pow]
    have hpow1 : (σ (-1) (σ a ζ)) ^ N = 1 := by
      have h1 : σ (-1) (σ a ζ) = σ (-a) ζ := by
        change (σ (-1) * σ a) ζ = σ (-a) ζ
        rw [← map_mul, neg_one_mul]
      rw [h1, hσ (-a), ← pow_mul]
      exact (hζ.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_right hpN _)
    rw [hpow1, one_mul]
  have hγ_mod : (γ ^ q) ^ N - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} :=
    pow_q_pow_sub_one_modEq_one_sq p q hqp γ hγ_cop
  have hγ_conj_mod : ((σ (-1) γ) ^ q) ^ N - 1 ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} := by
    have h := hmap_sq _ hγ_mod
    simpa [map_sub, map_pow, map_one] using h
  have hA_diff_mod : A ^ N - (σ (-1) A) ^ N ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} := by
    have hε_pow := unit_pow_eq_conj_pow p q hp3 hq.out hq3 hqp ζ hζ σ hσ ε
    have h1 : A ^ N = (ε : 𝓞 K) ^ N * B ^ N * (γ ^ q) ^ N := by
      rw [hA_eq, mul_pow, mul_pow]
    have h2 : (σ (-1) A) ^ N = (ε : 𝓞 K) ^ N * B ^ N * ((σ (-1) γ) ^ q) ^ N := by
      rw [hA_eq, map_mul, map_mul, map_pow, mul_pow, mul_pow, ← hε_pow, hB_pow]
    have h3 : A ^ N - (σ (-1) A) ^ N =
        (ε : 𝓞 K) ^ N * B ^ N * (((γ ^ q) ^ N - 1) - (((σ (-1) γ) ^ q) ^ N - 1)) := by
      rw [h1, h2]; ring
    rw [h3]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hγ_mod hγ_conj_mod)
  have hlin : A ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
      ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val) ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} :=
    elemGalPow_sub_zeta_pow_modEq p q N ζ hζ σ hσ θ x hqx hN
  have hlin_conj : (σ (-1) A) ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
      ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ a.val.val) ∈
      Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} := by
    have h := hmap_sq _ hlin
    have h_eq : σ (-1) (A ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
        ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val)) =
        (σ (-1) A) ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
        ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ a.val.val) := by
      simp only [map_sub, map_pow, map_one, map_mul, map_natCast, map_intCast, map_sum]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← map_pow, ← hσ (-a)]
      change (σ (-1) * σ (-a)) ζ = ζ ^ a.val.val
      rw [← map_mul, neg_one_mul, neg_neg, hσ a]
    rwa [h_eq] at h
  set S : 𝓞 K := ∑ b : (ZMod p)ˣ,
    (((θ (-b) : ℤ) - (θ b : ℤ) : ℤ) : 𝓞 K) * ζ ^ b.val.val
  have hS_eq : (∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val) -
      (∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ a.val.val) = S := by
    have hsum1 : ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val =
        ∑ b : (ZMod p)ˣ, (θ (-b) : 𝓞 K) * ζ ^ b.val.val := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod p)ˣ) _ _ fun a => ?_
      simp only [Equiv.neg_apply, neg_neg]
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [sub_mul]
  have hNxS : (N : 𝓞 K) * (x : 𝓞 K) * S ∈ Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} := by
    have hsub1 : (A ^ N - (σ (-1) A) ^ N) -
        ((A ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
          ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val)) -
         ((σ (-1) A) ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
          ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ a.val.val))) ∈
        Ideal.span {((q : ℤ) ^ 2 : 𝓞 K)} :=
      Ideal.sub_mem _ hA_diff_mod (Ideal.sub_mem _ hlin hlin_conj)
    have hident : (A ^ N - (σ (-1) A) ^ N) -
        ((A ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
          ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ (-a).val.val)) -
         ((σ (-1) A) ^ N - (1 - (N : 𝓞 K) * (x : 𝓞 K) *
          ∑ a : (ZMod p)ˣ, (θ a : 𝓞 K) * ζ ^ a.val.val))) =
        -((N : 𝓞 K) * (x : 𝓞 K) * S) := by
      rw [← hS_eq]; ring
    rw [hident] at hsub1
    exact (Ideal.neg_mem_iff _).mp hsub1
  obtain ⟨x', rfl⟩ := hqx
  by_contra hnot
  have hnot_x' : ¬ (q : ℤ) ∣ x' := by
    intro h
    obtain ⟨k, rfl⟩ := h
    exact hnot ⟨k, by ring⟩
  have hNx'S : (N : 𝓞 K) * (x' : 𝓞 K) * S ∈ Ideal.span {(q : 𝓞 K)} := by
    rw [Ideal.mem_span_singleton] at hNxS ⊢
    obtain ⟨r, hr⟩ := hNxS
    refine ⟨r, ?_⟩
    have hq_ne : (q : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
    apply mul_left_cancel₀ hq_ne
    have hr' : (q : 𝓞 K) * ((N : 𝓞 K) * (x' : 𝓞 K) * S) = (q : 𝓞 K) * ((q : 𝓞 K) * r) := by
      push_cast at hr ⊢
      linear_combination hr
    exact hr'
  let c : (ZMod p)ˣ → ℤ := fun b => (N : ℤ) * x' * ((θ (-b) : ℤ) - (θ b : ℤ))
  have hc_mem : ∑ b : (ZMod p)ˣ, (c b : 𝓞 K) * ζ ^ b.val.val ∈ Ideal.span {(q : 𝓞 K)} := by
    have hsum_eq : ∑ b : (ZMod p)ˣ, (c b : 𝓞 K) * ζ ^ b.val.val =
        (N : 𝓞 K) * (x' : 𝓞 K) * S := by
      simp only [c, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    rwa [hsum_eq]
  have hmod := coeff_modEq_of_sum_zeta_pow_mem_span p q hq.out ζ hζ c hc_mem
  have hq_ndvd_N : ¬ (q : ℤ) ∣ (N : ℤ) := by
    intro h
    have h1 : q ∣ N := Int.natCast_dvd_natCast.mp h
    have hpos : 1 ≤ p - 1 := by omega
    have h2 : q ∣ q ^ (p - 1) := dvd_pow_self q (by omega)
    have h3 : q ∣ 1 := by
      have hsub : q ^ (p - 1) - N = 1 := by
        have hge : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.out.pos
        omega
      rw [← hsub]
      exact Nat.dvd_sub h2 h1
    exact hq.out.not_dvd_one h3
  obtain ⟨a, b, hab⟩ := hnonconst
  have hcab := hmod a b
  have hdvd_prod : (q : ℤ) ∣
      (N : ℤ) * x' * (((θ a : ℤ) - (θ (-a) : ℤ)) - ((θ b : ℤ) - (θ (-b) : ℤ))) := by
    have h1 : (q : ℤ) ∣ c b - c a := hcab.dvd
    have h2 : c b - c a =
        (N : ℤ) * x' * (((θ a : ℤ) - (θ (-a) : ℤ)) - ((θ b : ℤ) - (θ (-b) : ℤ))) := by
      simp only [c]
      ring
    rwa [← h2]
  have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq.out
  rcases hq_prime_int.dvd_or_dvd hdvd_prod with hNx'_dvd | hdiff_dvd
  · rcases hq_prime_int.dvd_or_dvd hNx'_dvd with hN_dvd | hx'_dvd
    · exact hq_ndvd_N hN_dvd
    · exact hnot_x' hx'_dvd
  · exact hab (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdiff_dvd))

/-- **Unconditional Wieferich Criterion (Class-Number Coprime Case)**:
if `q` does not divide the class number of `CyclotomicField p ℚ`, then `q ^ 2 ∣ x` and
`p ^ (q - 1) ≡ 1 [MOD q ^ 2]`. -/
theorem wieferich_of_classNumber_not_dvd (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p)
    (hclass : ¬ q ∣ NumberField.classNumber (CyclotomicField p ℚ))
    (x u : ℤ) (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q)
    (hcop_qu : IsCoprime (q : ℤ) u) (hqx : (q : ℤ) ∣ x) :
    (q : ℤ) ^ 2 ∣ x ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  obtain ⟨ζ, hζ⟩ := exists_zeta_ringOfIntegers p
  obtain ⟨σ, hσ⟩ := exists_galoisAction_ringOfIntegers p ζ hζ
  obtain ⟨𝔞, h𝔞, h𝔞_cop⟩ :=
    exists_ideal_pow_eq_sub_zeta p q hp3 hq.out hqp ζ hζ x u hpx hu hsum hcop_qu
  set h : ℕ := NumberField.classNumber (CyclotomicField p ℚ) with hh_def
  let θ : (ZMod p)ˣ → ℕ := fun a => if a = 1 then h else 0
  have hprinc : (idealGalPow p σ θ 𝔞).IsPrincipal := by
    have hgal : idealGalPow p σ θ 𝔞 = 𝔞 ^ h := by
      unfold idealGalPow
      rw [Finset.prod_eq_single 1]
      · simp only [θ, ↓reduceIte, map_one]
        change (𝔞.map (RingHom.id _)) ^ h = 𝔞 ^ h
        rw [Ideal.map_id]
      · intro a _ ha
        simp [θ, ha]
      · intro h1
        exact absurd (Finset.mem_univ 1) h1
    rw [hgal]
    by_cases h𝔞0 : 𝔞 = ⊥
    · have hh0 : h ≠ 0 := NumberField.classNumber_ne_zero (CyclotomicField p ℚ)
      rw [h𝔞0, ← Ideal.zero_eq_bot, zero_pow hh0, Ideal.zero_eq_bot]
      exact ⟨0, by simp⟩
    · let I : nonZeroDivisors (Ideal (𝓞 (CyclotomicField p ℚ))) :=
        ⟨𝔞, mem_nonZeroDivisors_iff_ne_zero.mpr h𝔞0⟩
      have hpow : ClassGroup.mk0 (I ^ h) = 1 := by
        rw [map_pow, hh_def, NumberField.classNumber]
        exact pow_card_eq_one
      have hp' := (ClassGroup.mk0_eq_one_iff (I ^ h).2).mp hpow
      simpa [I] using hp'
  have hnonconst : ∃ a b : (ZMod p)ˣ,
      ¬ ((θ a : ℤ) - (θ (-a) : ℤ) ≡ (θ b : ℤ) - (θ (-b) : ℤ) [ZMOD (q : ℤ)]) := by
    have hneg1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
      intro h1
      have h2 : ((-1 : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p) := congrArg Units.val h1
      simp only [Units.val_neg, Units.val_one] at h2
      have h3 : (2 : ZMod p) = 0 := by
        have : (1 : ZMod p) - (-1 : ZMod p) = 0 := sub_eq_zero.mpr h2.symm
        norm_num at this
        exact this
      have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h3)
      have := Nat.le_of_dvd (by norm_num) hp2
      omega
    refine ⟨1, -1, ?_⟩
    simp only [θ, ↓reduceIte, hneg1, neg_neg, Nat.cast_zero, sub_zero, zero_sub]
    intro hmod
    have hdvd : (q : ℤ) ∣ -(h : ℤ) - (h : ℤ) := Int.modEq_iff_dvd.mp hmod
    have hdvd2 : (q : ℤ) ∣ ((2 * h : ℕ) : ℤ) := by
      have : -(h : ℤ) - (h : ℤ) = -((2 * h : ℕ) : ℤ) := by push_cast; ring
      rw [this] at hdvd
      exact dvd_neg.mp hdvd
    have hdvd_nat : q ∣ 2 * h := Int.ofNat_dvd.mp hdvd2
    rcases hq.out.dvd_mul.mp hdvd_nat with hq2 | hqh
    · have := Nat.le_of_dvd (by norm_num) hq2
      omega
    · exact hclass hqh
  have hq2x : (q : ℤ) ^ 2 ∣ x :=
    sq_dvd_x_of_galois_annihilator p q hp3 hq3 hqp ζ hζ σ hσ x u hpx hu hsum hcop_qu hqx
      𝔞 h𝔞 h𝔞_cop θ hprinc hnonconst
  refine ⟨hq2x, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have : NeZero (q ^ 2) := ⟨by positivity⟩
  have hx0 : (x : ZMod (q ^ 2)) = 0 := by
    obtain ⟨k, rfl⟩ := hq2x
    push_cast
    have : ((q : ZMod (q ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [this, zero_mul]
  have hsum_zmod : (p : ZMod (q ^ 2)) * (u : ZMod (q ^ 2)) ^ q = 1 := by
    have h1 := congrArg (Int.cast (R := ZMod (q ^ 2))) hsum
    push_cast at h1
    rw [← h1]
    have hp0 : 0 < p := by omega
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [hx0, zero_pow hi]
    · intro h0
      exact absurd (Finset.mem_range.mpr hp0) h0
  have hu_unit : IsUnit (u : ZMod (q ^ 2)) := by
    have hcop2 : IsCoprime ((q ^ 2 : ℕ) : ℤ) u := by
      simpa using hcop_qu.pow_left (m := 2)
    obtain ⟨a, b, hab⟩ := hcop2
    have h1 := congrArg (Int.cast (R := ZMod (q ^ 2))) hab
    push_cast at h1
    rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_add] at h1
    exact ⟨⟨(u : ZMod (q ^ 2)), (b : ZMod (q ^ 2)), by simpa [mul_comm] using h1, h1⟩, rfl⟩
  obtain ⟨u', hu'⟩ := hu_unit
  have hu_pow : (u : ZMod (q ^ 2)) ^ (q * (q - 1)) = 1 := by
    have htot : Nat.totient (q ^ 2) = q * (q - 1) := by
      rw [Nat.totient_prime_pow hq.out (by norm_num)]
      ring
    rw [← htot, ← hu']
    have hcard : Fintype.card (ZMod (q ^ 2))ˣ = Nat.totient (q ^ 2) :=
      ZMod.card_units_eq_totient (q ^ 2)
    rw [← hcard, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hpow := congrArg (fun z : ZMod (q ^ 2) => z ^ (q - 1)) hsum_zmod
  simp only [mul_pow, one_pow, ← pow_mul] at hpow
  rw [hu_pow, mul_one] at hpow
  exact hpow

/-- **Unconditional Double Wieferich Theorem (Class-Number Coprime Case)**:
if `x ^ p - y ^ q = 1` satisfies Cassels divisibility `p ∣ y` and `q ∣ x`, and neither `q` divides
the class number of `ℚ(ζ_p)` nor `p` divides the class number of `ℚ(ζ_q)`, then `q ^ 2 ∣ x`,
`p ^ 2 ∣ y`, and `(p, q)` is a double Wieferich pair. -/
theorem double_wieferich_of_classNumber_not_dvd (x y : ℤ) (p q : ℕ)
    [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : IsCatalanPrimeSol x y p q)
    (hpy : (p : ℤ) ∣ y) (hqx : (q : ℤ) ∣ x)
    (hcp : ¬ q ∣ NumberField.classNumber (CyclotomicField p ℚ))
    (hcq : ¬ p ∣ NumberField.classNumber (CyclotomicField q ℚ)) :
    (q : ℤ) ^ 2 ∣ x ∧ (p : ℤ) ^ 2 ∣ y ∧ IsDoubleWieferichPair p q := by
  obtain ⟨hpx, a, u, -, hu1, -, -, -, hsum, hy_eq, -⟩ :=
    cassels_factor_of_dvd x y p q h hpy
  have hcop_qu : IsCoprime (q : ℤ) u := by
    obtain ⟨s, t, hst⟩ := h.isCoprime_xy
    obtain ⟨k, hk⟩ := hqx
    refine ⟨s * k, t * ((p : ℤ) * a), ?_⟩
    calc
      s * k * (q : ℤ) + t * ((p : ℤ) * a) * u = s * ((q : ℤ) * k) + t * ((p : ℤ) * a * u) := by ring
      _ = s * x + t * y := by rw [← hk, ← hy_eq]
      _ = 1 := hst
  obtain ⟨hq2x, hw1⟩ :=
    wieferich_of_classNumber_not_dvd p q h.three_le_p h.three_le_q h.2.2.2.2.1.symm hcp
      x u hpx (by omega) hsum hcop_qu hqx
  obtain ⟨hqy, b, v, -, hv1, -, -, -, hsum', hx_eq, -⟩ :=
    cassels_factor_of_dvd (-y) (-x) q p h.symm (dvd_neg.mpr hqx)
  have hcop_pv : IsCoprime (p : ℤ) v := by
    obtain ⟨s, t, hst⟩ := h.isCoprime_xy
    obtain ⟨m, hm⟩ := hpy
    refine ⟨t * m, -s * ((q : ℤ) * b), ?_⟩
    calc
      t * m * (p : ℤ) + -s * ((q : ℤ) * b) * v = s * -((q : ℤ) * b * v) + t * ((p : ℤ) * m)
          := by ring
      _ = s * x + t * y := by rw [← hx_eq, neg_neg, ← hm]
      _ = 1 := hst
  obtain ⟨hp2ny, hw2⟩ :=
    wieferich_of_classNumber_not_dvd q p h.three_le_q h.three_le_p h.2.2.2.2.1 hcq
      (-y) v hqy (by omega) hsum' hcop_pv (dvd_neg.mpr hpy)
  have hp2y : (p : ℤ) ^ 2 ∣ y := dvd_neg.mp hp2ny
  refine ⟨hq2x, hp2y, ?_⟩
  have hp' : p.Prime := h.1
  have hq' : q.Prime := h.2.1
  have hp2 : p ≠ 2 := h.2.2.1
  have hq2 : q ≠ 2 := h.2.2.2.1
  have hpq : p ≠ q := h.2.2.2.2.1
  dsimp [IsDoubleWieferichPair]
  tauto

/-- The classical Stickelberger element `θ₂ : (ZMod p)ˣ → ℕ`, assigning `1` to `a` with
`2 * (a⁻¹).val.val ≥ p` (i.e. `⌊2 * a⁻¹ / p⌋`) and `0` otherwise. -/
def stickelbergerTwo (p : ℕ) : (ZMod p)ˣ → ℕ :=
  fun a => (2 * (a⁻¹).val.val) / p

/-- For any odd primes `p, q`, the antisymmetric coefficients of `stickelbergerTwo p` are not
constant modulo `q` (taking values `1` and `-1`, which are incongruent modulo any odd `q`). -/
lemma stickelbergerTwo_antisym_not_const (p q : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (_hq : q.Prime) (hq3 : 3 ≤ q) :
    ∃ a b : (ZMod p)ˣ,
      ¬ ((stickelbergerTwo p a : ℤ) - (stickelbergerTwo p (-a) : ℤ) ≡
        (stickelbergerTwo p b : ℤ) - (stickelbergerTwo p (-b) : ℤ) [ZMOD (q : ℤ)]) := by
  refine ⟨1, -1, ?_⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have h0 : stickelbergerTwo p 1 = 0 := by
    simp only [stickelbergerTwo, inv_one, Units.val_one, ZMod.val_one, mul_one]
    exact Nat.div_eq_of_lt (by omega)
  have hneg1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add_one,
      Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have h1 : stickelbergerTwo p (-1) = 1 := by
    simp only [stickelbergerTwo, inv_neg, inv_one, Units.val_neg, Units.val_one]
    rw [hneg1, ZMod.val_natCast_of_lt (by omega)]
    rw [show 2 * (p - 1) = (p - 2) + p by omega, Nat.add_div_right _ (by omega),
      Nat.div_eq_of_lt (by omega)]
  rw [neg_neg, h0, h1]
  intro hmod
  have hdvd : (q : ℤ) ∣ 2 := by
    simpa using hmod.dvd
  have hle : (q : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
  omega

/-- **Stickelberger-Element Wieferich Criterion**: whenever
`idealGalPow p σ (stickelbergerTwo p) 𝔞` is principal for the ideal `𝔞` with
`(x - ζ) = (1 - ζ) * 𝔞 ^ q`, we obtain `q ^ 2 ∣ x` and `p ^ (q - 1) ≡ 1 [MOD q ^ 2]`. -/
theorem wieferich_of_stickelberger_two (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hqp : q ≠ p)
    (ζ : 𝓞 (CyclotomicField p ℚ)) (hζ : IsPrimitiveRoot ζ p)
    (σ : (ZMod p)ˣ →* (𝓞 (CyclotomicField p ℚ) ≃+* 𝓞 (CyclotomicField p ℚ)))
    (hσ : ∀ a : (ZMod p)ˣ, σ a ζ = ζ ^ a.val.val)
    (x u : ℤ) (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = (p : ℤ) * u ^ q)
    (hcop_qu : IsCoprime (q : ℤ) u) (hqx : (q : ℤ) ∣ x)
    (𝔞 : Ideal (𝓞 (CyclotomicField p ℚ)))
    (h𝔞 : Ideal.span {((x : 𝓞 (CyclotomicField p ℚ)) - ζ)} = Ideal.span {(1 - ζ)} * 𝔞 ^ q)
    (h𝔞_cop : IsCoprime 𝔞 (Ideal.span {(q : 𝓞 (CyclotomicField p ℚ))}))
    (hstick : (idealGalPow p σ (stickelbergerTwo p) 𝔞).IsPrincipal) :
    (q : ℤ) ^ 2 ∣ x ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hq2x := sq_dvd_x_of_galois_annihilator p q hp3 hq3 hqp ζ hζ σ hσ x u hpx hu hsum hcop_qu
    hqx 𝔞 h𝔞 h𝔞_cop (stickelbergerTwo p) hstick
    (stickelbergerTwo_antisym_not_const p q hp3 hq.out hq3)
  exact ⟨hq2x, wieferich_of_sq_dvd p q hp.out hq.out hqp x u hsum hcop_qu hq2x⟩

end Cyclotomic

end PaperLib.NumberTheory.Cyclotomic.Catalan.CasselsWieferich
