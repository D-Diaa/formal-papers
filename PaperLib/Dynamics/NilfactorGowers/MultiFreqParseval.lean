module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqKernel

/-!
# Prime-Block Character Orthogonality and Parseval Identity

This module establishes the CRT bijection on pure prime blocks `B ⊆ ps.P`, root-of-unity
character orthogonality on `unitFracSet d Q`, and the exact Parseval identity
`finAvgOn_sq_blockContFunc_iwBump` expressing the residue-averaged squared norm of
`blockContFunc ps (A ∪ B) (iwBump d R)` as a sum over `pureFreqs d ps B`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.IonescuWainger

@[expose] public section

/-- Product of prime-power moduli `ps.q p` over a prime block `B`. -/
def pureMod (ps : PrimeGrid) (B : Finset ℕ) : ℕ :=
  ∏ p ∈ B, ps.q p

/-- The pure prime-block frequencies in `unitFracSet d (pureMod ps B)` whose prime support inside
`ps.P` is equal to `B`. -/
def pureFreqs (d : ℕ) (ps : PrimeGrid) (B : Finset ℕ) : Finset (Fin d → ℚ) :=
  (unitFracSet d (pureMod ps B)).filter fun θ ↦ suppPrimes ps.P θ = B

end

public section

lemma pureMod_pos (ps : PrimeGrid) {B : Finset ℕ} (hBP : B ⊆ ps.P) :
    0 < pureMod ps B :=
  Finset.prod_pos fun p hp ↦ by
    obtain ⟨e, _, heq⟩ := ps.hq_pow p (hBP hp)
    rw [heq]; exact pow_pos (ps.hprime p (hBP hp)).pos e

lemma pureMod_dvd_of_subset (ps : PrimeGrid) {B₁ B₂ : Finset ℕ}
    (hsub : B₁ ⊆ B₂) : pureMod ps B₁ ∣ pureMod ps B₂ := by
  classical
  refine ⟨∏ p ∈ B₂ \ B₁, ps.q p, ?_⟩
  rw [pureMod, pureMod, mul_comm, Finset.prod_sdiff hsub]

lemma blockMod_union_disjoint (ps : PrimeGrid) {A B : Finset ℕ}
    (hAB : Disjoint A B) :
    ps.blockMod (A ∪ B) = ps.blockMod A * pureMod ps B := by
  change ps.Q₀ * ∏ p ∈ A ∪ B, ps.q p = (ps.Q₀ * ∏ p ∈ A, ps.q p) * ∏ p ∈ B, ps.q p
  rw [Finset.prod_union hAB, mul_assoc]

lemma coprime_blockMod_pureMod (ps : PrimeGrid) {A B : Finset ℕ}
    (hAP : A ⊆ ps.P) (hBP : B ⊆ ps.P) (hAB : Disjoint A B) :
    Nat.Coprime (ps.blockMod A) (pureMod ps B) := by
  change Nat.Coprime (ps.Q₀ * ∏ p ∈ A, ps.q p) (∏ p ∈ B, ps.q p)
  refine Nat.Coprime.mul_left
    (Nat.Coprime.prod_right fun p hp ↦ nat_coprime_Q₀_q ps (hBP hp))
    (Nat.Coprime.prod_left fun p₁ hp₁ ↦ Nat.Coprime.prod_right fun p₂ hp₂ ↦
      nat_coprime_q_q_of_ne ps (hAP hp₁) (hBP hp₂)
        (fun h ↦ Finset.disjoint_left.mp hAB hp₁ (h ▸ hp₂)))

lemma mem_pureFreqs {d : ℕ} {ps : PrimeGrid} {B : Finset ℕ} (hBP : B ⊆ ps.P)
    {θ : Fin d → ℚ} :
    θ ∈ pureFreqs d ps B ↔
      θ ∈ unitFracSet d (pureMod ps ps.P) ∧ suppPrimes ps.P θ = B := by
  classical
  simp only [pureFreqs, Finset.mem_filter]
  constructor
  · rintro ⟨hθ, hsupp⟩
    exact ⟨unitFracSet_subset_of_dvd (pureMod_pos ps hBP) (pureMod_pos ps Finset.Subset.rfl)
      (pureMod_dvd_of_subset ps hBP) hθ, hsupp⟩
  · rintro ⟨hθP, hsupp⟩
    refine ⟨(mem_unitFracSet (pureMod_pos ps hBP)).mpr fun i ↦ ?_, hsupp⟩
    obtain ⟨h0, hlt, hdP⟩ := (mem_unitFracSet (pureMod_pos ps Finset.Subset.rfl)).mp hθP i
    refine ⟨h0, hlt, ?_⟩
    have hsplit : pureMod ps ps.P = pureMod ps B * ∏ p ∈ ps.P \ B, ps.q p := by
      rw [pureMod, pureMod, mul_comm, Finset.prod_sdiff hBP]
    rw [hsplit] at hdP
    have hcop : Nat.Coprime (θ i).den (∏ p ∈ ps.P \ B, ps.q p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hpP : p ∈ ps.P := (Finset.mem_sdiff.mp hp).1
      have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
      obtain ⟨e, _, heq⟩ := ps.hq_pow p hpP
      rw [heq]
      refine Nat.Coprime.pow_right e
        (Nat.Coprime.symm ((ps.hprime p hpP).coprime_iff_not_dvd.mpr fun hp_den ↦ ?_))
      have hmem : p ∈ suppPrimes ps.P θ := Finset.mem_filter.mpr ⟨hpP, i, hp_den⟩
      rw [hsupp] at hmem
      exact hpB hmem
    exact hcop.dvd_of_dvd_mul_right hdP

lemma disjoint_pureFreqs {d : ℕ} {ps : PrimeGrid} {B₁ B₂ : Finset ℕ}
    (h₁ : B₁ ⊆ ps.P) (h₂ : B₂ ⊆ ps.P) (hne : B₁ ≠ B₂) :
    Disjoint (pureFreqs d ps B₁) (pureFreqs d ps B₂) := by
  rw [Finset.disjoint_left]
  intro θ hθ₁ hθ₂
  exact hne (((mem_pureFreqs h₁).mp hθ₁).2.symm.trans ((mem_pureFreqs h₂).mp hθ₂).2)

end

private lemma primeMod_of_mem (ps : PrimeGrid) {p : ℕ} (hp : p ∈ ps.P) :
    primeMod ps p = ps.q p := by
  change (if p ∈ ps.P then ps.q p else 1) = ps.q p
  simp [hp]

private lemma unitFracSet_pureMod_eq_biUnion {d : ℕ} (ps : PrimeGrid)
    {B : Finset ℕ} (hBP : B ⊆ ps.P) :
    unitFracSet d (pureMod ps B) = B.powerset.biUnion (pureFreqs d ps) := by
  classical
  ext θ
  simp only [Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · intro hθ
    refine ⟨suppPrimes ps.P θ, fun p hp ↦ ?_, ?_⟩
    · obtain ⟨hpP, i, hpdvd⟩ := Finset.mem_filter.mp hp
      by_contra hpB
      have hden_dvd : (θ i).den ∣ pureMod ps B :=
        ((mem_unitFracSet (pureMod_pos ps hBP)).mp hθ i).2.2
      have hdvd_prod : p ∣ ∏ q ∈ B, ps.q q := hpdvd.trans hden_dvd
      have hex_q : ∃ q ∈ B, p ∣ ps.q q := by
        refine Finset.induction_on B ?_ ?_ hdvd_prod
        · intro h1; exact absurd (Nat.dvd_one.mp h1) (ps.hprime p hpP).ne_one
        · intro a s ha ih hprod
          rw [Finset.prod_insert ha] at hprod
          rcases (ps.hprime p hpP).dvd_mul.mp hprod with hpa | hps
          · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
          · obtain ⟨q, hqs, hpq⟩ := ih hps
            exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
      obtain ⟨q, hqB, hpq⟩ := hex_q
      obtain ⟨e, _, heq⟩ := ps.hq_pow q (hBP hqB)
      rw [heq] at hpq
      have hpeq : p = q :=
        (Nat.prime_dvd_prime_iff_eq (ps.hprime p hpP) (ps.hprime q (hBP hqB))).mp
          ((ps.hprime p hpP).dvd_of_dvd_pow hpq)
      exact hpB (hpeq ▸ hqB)
    · have hsub : suppPrimes ps.P θ ⊆ ps.P := Finset.filter_subset _ _
      exact (mem_pureFreqs hsub).mpr ⟨unitFracSet_subset_of_dvd (pureMod_pos ps hBP)
        (pureMod_pos ps Finset.Subset.rfl) (pureMod_dvd_of_subset ps hBP) hθ, rfl⟩
  · rintro ⟨T, hTB, hθT⟩
    have hTP : T ⊆ ps.P := hTB.trans hBP
    have hθu : θ ∈ unitFracSet d (pureMod ps T) := (Finset.mem_filter.mp hθT).1
    exact unitFracSet_subset_of_dvd (pureMod_pos ps hTP) (pureMod_pos ps hBP)
      (pureMod_dvd_of_subset ps hTB) hθu

private noncomputable def crtPrimeEquiv {d : ℕ} (ps : PrimeGrid) {B : Finset ℕ}
    (hBP : B ⊆ ps.P) :
    (Fin d → Fin (pureMod ps B)) ≃ ((p : B) → PrimeRes d ps p.1) := by
  let Φ : (Fin d → Fin (pureMod ps B)) → ((p : B) → PrimeRes d ps p.1) :=
    fun r p i ↦ ((r i : ℕ) : ZMod (primeMod ps p.1))
  have hinj : Function.Injective Φ := by
    intro r₁ r₂ hEq
    funext i
    have hdvd : (pureMod ps B : ℤ) ∣ ((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ) := by
      refine int_dvd_prod_of_pairwise_coprime B ps.q _
        (fun p₁ hp₁ p₂ hp₂ hne ↦ nat_coprime_q_q_of_ne ps (hBP hp₁) (hBP hp₂) hne) ?_
      intro p hp
      have hpP : p ∈ ps.P := hBP hp
      have hi : (((r₁ i : ℕ) : ℤ) : ZMod (primeMod ps p)) =
          (((r₂ i : ℕ) : ℤ) : ZMod (primeMod ps p)) := by
        simpa [Φ] using congrFun (congrFun hEq ⟨p, hp⟩) i
      have hmod_eq : primeMod ps p = ps.q p := primeMod_of_mem ps hpP
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi.symm
      rwa [hmod_eq] at hd
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c = 0 := by
      by_contra hne0
      have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne0
      have habs : (pureMod ps B : ℤ) ≤ |((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ)| := by
        rw [hc, abs_mul, abs_of_pos (Int.natCast_pos.mpr (pureMod_pos ps hBP))]
        nlinarith
      have hlt : |((r₁ i : ℕ) : ℤ) - ((r₂ i : ℕ) : ℤ)| < (pureMod ps B : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      linarith
    rw [hc0, mul_zero] at hc
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin d → Fin (pureMod ps B)) =
      Fintype.card ((p : B) → PrimeRes d ps p.1) := by
    rw [Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [pureMod, ← Finset.prod_pow, ← Finset.prod_coe_sort B]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      primeMod_of_mem ps (hBP p.2)]
  exact Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩)

private lemma sum_roots_of_unity_eq {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    (∑ a : Fin Q,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((a : ℕ) : ℂ) / (Q : ℂ))) =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ))
  have hpow : ∀ a : Fin Q,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((a : ℕ) : ℂ) / (Q : ℂ)) =
        w ^ (a : ℕ) := fun a ↦ by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun n ↦ w ^ n)]
  have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hw1 : w = 1 := by
      dsimp only [w]
      have harg : 2 * Real.pi * Complex.I * ((Q * t : ℤ) : ℂ) / (Q : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hQc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hrat : (m : ℂ) = (t : ℂ) * (Q : ℂ) := by
        have h1 : (m : ℂ) / (Q : ℂ) = (t : ℂ) := by
          apply mul_left_cancel₀ h2piI
          have h2 : 2 * Real.pi * Complex.I * ((m : ℂ) / (Q : ℂ)) =
              2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) := by ring
          rw [h2, ht]; ring
        exact (div_eq_iff hQc).mp h1
      have hint : m = t * (Q : ℤ) := by exact_mod_cast hrat
      exact hdvd ⟨t, by linarith⟩
    have hwQ : w ^ Q = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have harg : (Q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hQc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hw_ne, hwQ, sub_self, zero_div]

private lemma sum_unitFracSet_exp_eq {d Q : ℕ} (hQ : 0 < Q) (m : Fin d → ℤ) :
    (∑ θ ∈ unitFracSet d Q,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * (θ i : ℂ))) =
      if ∀ i : Fin d, (Q : ℤ) ∣ m i then (Q : ℂ) ^ d else 0 := by
  classical
  let φ : (Fin d → Fin Q) → (Fin d → ℚ) := fun a i ↦ ((a i : ℕ) : ℚ) / (Q : ℚ)
  have hQpos_q : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hinj : Function.Injective φ := fun a b hEq ↦ funext fun i ↦ Fin.ext <| by
    have hi : ((a i : ℕ) : ℚ) / (Q : ℚ) = ((b i : ℕ) : ℚ) / (Q : ℚ) := congrFun hEq i
    have hnat : ((a i : ℕ) : ℚ) = ((b i : ℕ) : ℚ) :=
      mul_right_cancel₀ (inv_ne_zero hQpos_q.ne') (by simpa [div_eq_mul_inv] using hi)
    exact_mod_cast hnat
  have himg : (Finset.univ : Finset (Fin d → Fin Q)).image φ = unitFracSet d Q := by
    ext θ
    change θ ∈ (Finset.univ : Finset (Fin d → Fin Q)).image φ ↔
      θ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range Q).image fun a i ↦ (a i : ℚ) / (Q : ℚ)
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun i ↦ (a i : ℕ), fun i ↦ (a i).2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun i ↦ ⟨a i, ha i⟩, rfl⟩
  rw [← himg, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  have hprod : ∀ a : Fin d → Fin Q,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (m i : ℂ) * ((φ a i : ℚ) : ℂ)) =
        ∏ i : Fin d,
          Complex.exp
            (2 * Real.pi * Complex.I * (m i : ℂ) * ((a i : ℕ) : ℂ) / (Q : ℂ)) := by
    intro a
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [φ]; push_cast; congr 1; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin Q) ↦
    Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * ((a : ℕ) : ℂ) / (Q : ℂ)))]
  simp_rw [sum_roots_of_unity_eq hQ]
  by_cases hall : ∀ i : Fin d, (Q : ℤ) ∣ m i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

private lemma sum_fin_exp_unitFrac_eq {d Q : ℕ} (hQ : 0 < Q)
    {θ₁ θ₂ : Fin d → ℚ}
    (h₁ : θ₁ ∈ unitFracSet d Q) (h₂ : θ₂ ∈ unitFracSet d Q) :
    (∑ r : Fin d → Fin Q,
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((r i : ℕ) : ℂ) * ((θ₂ i : ℂ) - (θ₁ i : ℂ)))) =
      if θ₁ = θ₂ then (Q : ℂ) ^ d else 0 := by
  classical
  let m : Fin d → ℤ := fun i ↦
    (θ₂ i).num * ((Q / (θ₂ i).den : ℕ) : ℤ) -
      (θ₁ i).num * ((Q / (θ₁ i).den : ℕ) : ℤ)
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hdiff : ∀ i : Fin d,
      ((θ₂ i : ℂ) - (θ₁ i : ℂ)) = (m i : ℂ) / (Q : ℂ) := fun i ↦ by
    obtain ⟨_, _, hd₁⟩ := (mem_unitFracSet hQ).mp h₁ i
    obtain ⟨_, _, hd₂⟩ := (mem_unitFracSet hQ).mp h₂ i
    have hq : ∀ (q : ℚ), q.den ∣ Q →
        q * (Q : ℚ) = ((q.num * ((Q / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
      intro q hd
      have hQeq : (Q : ℚ) = (q.den : ℚ) * ((Q / q.den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      calc q * (Q : ℚ)
          = (q * (q.den : ℚ)) * ((Q / q.den : ℕ) : ℚ) := by rw [hQeq]; ring
        _ = (q.num : ℚ) * ((Q / q.den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = ((q.num * ((Q / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    have hrat : θ₂ i - θ₁ i = (m i : ℚ) / (Q : ℚ) := by
      rw [eq_div_iff hQpos.ne', sub_mul, hq (θ₂ i) hd₂, hq (θ₁ i) hd₁]
      dsimp only [m]; push_cast; ring
    have hcast : ((θ₂ i - θ₁ i : ℚ) : ℂ) = (((m i : ℚ) / (Q : ℚ) : ℚ) : ℂ) :=
      congrArg Rat.cast hrat
    simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hcast
  have hprod : ∀ r : Fin d → Fin Q,
      Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((r i : ℕ) : ℂ) * ((θ₂ i : ℂ) - (θ₁ i : ℂ))) =
        ∏ i : Fin d,
          Complex.exp
            (2 * Real.pi * Complex.I * (m i : ℂ) * ((r i : ℕ) : ℂ) / (Q : ℂ)) := by
    intro r
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hdiff i]; congr 1; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin Q) ↦
    Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * ((a : ℕ) : ℂ) / (Q : ℂ)))]
  simp_rw [sum_roots_of_unity_eq hQ]
  have hdvd_iff : ∀ i : Fin d, (Q : ℤ) ∣ m i ↔ θ₁ i = θ₂ i := fun i ↦ by
    obtain ⟨h0₁, hlt₁, _⟩ := (mem_unitFracSet hQ).mp h₁ i
    obtain ⟨h0₂, hlt₂, _⟩ := (mem_unitFracSet hQ).mp h₂ i
    have hrat : (θ₂ i - θ₁ i) * (Q : ℚ) = (m i : ℚ) := by
      have h1 : ((θ₂ i : ℂ) - (θ₁ i : ℂ)) * (Q : ℂ) = (m i : ℂ) := by
        rw [hdiff i, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hQ.ne')]
      have h2 : (((θ₂ i - θ₁ i) * (Q : ℚ) : ℚ) : ℂ) = ((m i : ℚ) : ℂ) := by
        simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast] using h1
      exact Rat.cast_injective h2
    have hlt : |m i| < (Q : ℤ) := by
      have hq_abs : |(m i : ℚ)| < (Q : ℚ) := by
        rw [← hrat, abs_mul, abs_of_pos hQpos]
        have hsub_lt : |θ₂ i - θ₁ i| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith
      exact_mod_cast hq_abs
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne0
        have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne0
        have habs : (Q : ℤ) ≤ |m i| := by
          rw [hc, abs_mul, abs_of_pos (Int.natCast_pos.mpr hQ)]
          nlinarith
        linarith
      rw [hc0, mul_zero] at hc
      rw [hc, Int.cast_zero, mul_eq_zero] at hrat
      have hsub0 : θ₂ i - θ₁ i = 0 := hrat.resolve_right hQpos.ne'
      linarith
    · intro hEq
      have hm0 : (m i : ℚ) = 0 := by rw [← hrat, hEq, sub_self, zero_mul]
      have : m i = 0 := by exact_mod_cast hm0
      rw [this]; exact dvd_zero _
  by_cases hEq : θ₁ = θ₂
  · subst hEq
    have hall : ∀ i : Fin d, (Q : ℤ) ∣ m i := fun i ↦ (hdvd_iff i).mpr rfl
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ i : Fin d, θ₁ i ≠ θ₂ i := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hnd : ¬ (Q : ℤ) ∣ m i := mt (hdvd_iff i).mp hi
    simp [hnd]

public section

/-- **Exact Parseval Identity over `g_B`**: averaging `‖blockContFunc ps (A ∪ B) (iwBump d R)‖²`
over the prime-residue coordinates in `B` yields the exact sum of squared norms over pure `B`-block
frequencies `θ ∈ pureFreqs d ps B`. -/
public theorem finAvgOn_sq_blockContFunc_iwBump {d : ℕ} (ps : PrimeGrid)
    {A B : Finset ℕ} (hBP : B ⊆ ps.P) (hAB : Disjoint A B)
    {R : ℝ} (hR : 0 < R) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (gA : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    finAvgOn B gA (fun g ↦ ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x‖ ^ 2) =
      ∑ θ ∈ pureFreqs d ps B,
        ‖∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) * ((ps.blockMod A' : ℂ) ^ d) *
          ∑ y ∈ hf.toFinset,
            Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
              iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))‖ ^ 2 := by
  classical
  let QB : ℕ := pureMod ps B
  have hQB_pos : 0 < QB := pureMod_pos ps hBP
  let C_coeff : (Fin d → ℚ) → ℂ := fun θ ↦
    ∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) * ((ps.blockMod A' : ℂ) ^ d) *
      ∑ y ∈ hf.toFinset,
        Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
          iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))
  -- Identify `blockContFunc ps (A ∪ B)` with a pure-`B` character sum.
  have hblock_eq : ∀ rB : Fin d → Fin QB,
      let g : ∀ p, PrimeRes d ps p :=
        fun p ↦ if h : p ∈ B then crtPrimeEquiv ps hBP rB ⟨p, h⟩ else gA p
      blockContFunc ps (A ∪ B) (iwBump d R) f g₀ g x =
        ∑ θ ∈ pureFreqs d ps B,
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) * C_coeff θ := by
    intro rB
    let g : ∀ p, PrimeRes d ps p :=
      fun p ↦ if h : p ∈ B then crtPrimeEquiv ps hBP rB ⟨p, h⟩ else gA p
    change ∑ S' ∈ (A ∪ B).powerset, ((-1 : ℂ) ^ ((A ∪ B).card - S'.card)) *
      resContFunc ps S' (iwBump d R) f g₀ g x = _
    have hpow_eq :
        (∑ S' ∈ (A ∪ B).powerset, ((-1 : ℂ) ^ ((A ∪ B).card - S'.card)) *
            resContFunc ps S' (iwBump d R) f g₀ g x) =
        ∑ B' ∈ B.powerset, ((-1 : ℂ) ^ (B.card - B'.card)) *
          ∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) *
            resContFunc ps (A' ∪ B') (iwBump d R) f g₀ g x := by
      have himg :
          (A.powerset ×ˢ B.powerset).image (fun p ↦ p.1 ∪ p.2) = (A ∪ B).powerset := by
        ext S'; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨A', B'⟩, ⟨hA', hB'⟩, rfl⟩
          exact Finset.union_subset_union hA' hB'
        · intro hS'
          refine ⟨⟨S' ∩ A, S' ∩ B⟩,
            ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_⟩
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS']
      have hinj : ∀ p₁ ∈ A.powerset ×ˢ B.powerset, ∀ p₂ ∈ A.powerset ×ˢ B.powerset,
          p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 → p₁ = p₂ := by
        rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hEq
        simp only [Finset.mem_product, Finset.mem_powerset] at h₁ h₂
        dsimp only at hEq
        have hAeq : A₁ = A₂ := by
          ext p; constructor <;> intro hp
          · have : p ∈ A₂ ∪ B₂ := hEq ▸ Finset.mem_union_left B₁ hp
            exact (Finset.mem_union.mp this).resolve_right fun hB₂ ↦
              Finset.disjoint_left.mp hAB (h₁.1 hp) (h₂.2 hB₂)
          · have : p ∈ A₁ ∪ B₁ := hEq.symm ▸ Finset.mem_union_left B₂ hp
            exact (Finset.mem_union.mp this).resolve_right fun hB₁ ↦
              Finset.disjoint_left.mp hAB (h₂.1 hp) (h₁.2 hB₁)
        have hBeq : B₁ = B₂ := by
          ext p; constructor <;> intro hp
          · have : p ∈ A₂ ∪ B₂ := hEq ▸ Finset.mem_union_right A₁ hp
            exact (Finset.mem_union.mp this).resolve_left fun hA₂ ↦
              Finset.disjoint_left.mp hAB (h₂.1 hA₂) (h₁.2 hp)
          · have : p ∈ A₁ ∪ B₁ := hEq.symm ▸ Finset.mem_union_right A₂ hp
            exact (Finset.mem_union.mp this).resolve_left fun hA₁ ↦
              Finset.disjoint_left.mp hAB (h₁.1 hA₁) (h₂.2 hp)
        exact Prod.ext hAeq hBeq
      rw [← himg, Finset.sum_image hinj, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun B' hB' ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A' hA' ↦ ?_
      have hA'sub : A' ⊆ A := Finset.mem_powerset.mp hA'
      have hB'sub : B' ⊆ B := Finset.mem_powerset.mp hB'
      have hdisj' : Disjoint A' B' := hAB.mono hA'sub hB'sub
      have hcard_eq :
          (A ∪ B).card - (A' ∪ B').card = (B.card - B'.card) + (A.card - A'.card) := by
        rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hdisj']
        have h1 : A'.card ≤ A.card := Finset.card_le_card hA'sub
        have h2 : B'.card ≤ B.card := Finset.card_le_card hB'sub
        omega
      rw [hcard_eq, pow_add]; ring
    rw [hpow_eq]
    have hres_exp : ∀ B' ∈ B.powerset, ∀ A' ∈ A.powerset,
        resContFunc ps (A' ∪ B') (iwBump d R) f g₀ g x =
          ∑ θ ∈ unitFracSet d (pureMod ps B'),
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
              (((ps.blockMod A' : ℂ) ^ d) * ∑ y ∈ hf.toFinset,
                Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                  iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))) := by
      intro B' hB' A' hA'
      have hA'sub : A' ⊆ A := Finset.mem_powerset.mp hA'
      have hB'sub : B' ⊆ B := Finset.mem_powerset.mp hB'
      have hB'P : B' ⊆ ps.P := hB'sub.trans hBP
      have hdisj' : Disjoint A' B' := hAB.mono hA'sub hB'sub
      rw [resContFunc_iwBump_eq_sum ps (A' ∪ B') hR hf g₀ g x,
        blockMod_union_disjoint ps hdisj', Nat.cast_mul, mul_pow]
      have hmatch_iff : ∀ y : Fin d → ℤ,
          matchesBlock ps (A' ∪ B') g₀ g y ↔
            matchesBlock ps A' g₀ gA y ∧
              ∀ i : Fin d, (pureMod ps B' : ℤ) ∣ (y i - ((rB i : ℕ) : ℤ)) := fun y ↦ by
        change ((∀ i : Fin d, (y i : ZMod ps.Q₀) = g₀ i) ∧
            (∀ p ∈ A' ∪ B', ∀ i : Fin d, (y i : ZMod (primeMod ps p)) = g p i)) ↔
          ((∀ i : Fin d, (y i : ZMod ps.Q₀) = g₀ i) ∧
            (∀ p ∈ A', ∀ i : Fin d, (y i : ZMod (primeMod ps p)) = gA p i)) ∧
          ∀ i : Fin d, (pureMod ps B' : ℤ) ∣ (y i - ((rB i : ℕ) : ℤ))
        simp only [Finset.mem_union]
        constructor
        · rintro ⟨h0, hAB'⟩
          refine ⟨⟨h0, fun p hp i ↦ ?_⟩, fun i ↦ ?_⟩
          · have hnotB : p ∉ B := fun hpB ↦ Finset.disjoint_left.mp hAB (hA'sub hp) hpB
            have h1 := hAB' p (Or.inl hp) i
            simpa [g, hnotB] using h1
          · refine int_dvd_prod_of_pairwise_coprime B' ps.q _
              (fun p₁ hp₁ p₂ hp₂ hne ↦
                nat_coprime_q_q_of_ne ps (hB'P hp₁) (hB'P hp₂) hne) ?_
            intro p hp
            have hpB : p ∈ B := hB'sub hp
            have hpP : p ∈ ps.P := hB'P hp
            have h1 := hAB' p (Or.inr hp) i
            have hg_eq : g p i = ((rB i : ℕ) : ZMod (primeMod ps p)) := by
              simp [g, hpB, crtPrimeEquiv]
            rw [hg_eq] at h1
            have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub ((rB i : ℕ) : ℤ) (y i)
              (primeMod ps p)).mp (by simpa using h1.symm)
            have hmod : primeMod ps p = ps.q p := primeMod_of_mem ps hpP
            rwa [hmod] at hd
        · rintro ⟨⟨h0, hA'm⟩, hdvd⟩
          refine ⟨h0, fun p hp i ↦ ?_⟩
          rcases hp with hpA' | hpB'
          · have hnotB : p ∉ B := fun hpB ↦ Finset.disjoint_left.mp hAB (hA'sub hpA') hpB
            simpa [g, hnotB] using hA'm p hpA' i
          · have hpB : p ∈ B := hB'sub hpB'
            have hpP : p ∈ ps.P := hB'P hpB'
            have hmod : primeMod ps p = ps.q p := primeMod_of_mem ps hpP
            have hpdvd_pm : (ps.q p : ℤ) ∣ (pureMod ps B' : ℤ) := by
              exact_mod_cast Finset.dvd_prod_of_mem ps.q hpB'
            have hd : (primeMod ps p : ℤ) ∣ (y i - ((rB i : ℕ) : ℤ)) := by
              rw [hmod]; exact hpdvd_pm.trans (hdvd i)
            have hcast := ((ZMod.intCast_eq_intCast_iff_dvd_sub ((rB i : ℕ) : ℤ) (y i)
              (primeMod ps p)).mpr hd).symm
            have hg_eq : g p i = ((rB i : ℕ) : ZMod (primeMod ps p)) := by
              simp [g, hpB, crtPrimeEquiv]
            rw [hg_eq]
            simpa using hcast
      have hterm_y : ∀ y ∈ hf.toFinset,
          ((pureMod ps B' : ℂ) ^ d) *
              (Set.indicator {z | matchesBlock ps (A' ∪ B') g₀ g z} f y *
                iwKernel d R (fun i ↦ x i - (y i : ℝ))) =
            ∑ θ ∈ unitFracSet d (pureMod ps B'),
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
                (Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                  iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))) := fun y _ ↦ by
        have hsum_θ := sum_unitFracSet_exp_eq (pureMod_pos ps hB'P)
          (fun i ↦ y i - ((rB i : ℕ) : ℤ))
        have hrhs :
            (∑ θ ∈ unitFracSet d (pureMod ps B'),
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
                (Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                  iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ)))) =
            (∑ θ ∈ unitFracSet d (pureMod ps B'),
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((y i - ((rB i : ℕ) : ℤ) : ℤ) : ℂ) * (θ i : ℂ))) *
              (Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                iwKernel d R (fun i ↦ x i - (y i : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          have hexp :
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((y i - ((rB i : ℕ) : ℤ) : ℤ) : ℂ) * (θ i : ℂ)) := by
            rw [← Complex.exp_add]; congr 1
            simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
            ring
          linear_combination (Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
            iwKernel d R (fun i ↦ x i - (y i : ℝ))) * hexp
        rw [hrhs, hsum_θ]
        by_cases hA'y : matchesBlock ps A' g₀ gA y
        · by_cases hB'y : ∀ i : Fin d, (pureMod ps B' : ℤ) ∣ (y i - ((rB i : ℕ) : ℤ))
          · have hm : matchesBlock ps (A' ∪ B') g₀ g y := (hmatch_iff y).mpr ⟨hA'y, hB'y⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hA'y]
            simp [hB'y]
          · have hnm : ¬ matchesBlock ps (A' ∪ B') g₀ g y :=
              fun hm ↦ hB'y ((hmatch_iff y).mp hm).2
            rw [Set.indicator_of_notMem hnm]
            simp only [hB'y, ↓reduceIte, zero_mul, mul_zero]
        · have hnm : ¬ matchesBlock ps (A' ∪ B') g₀ g y :=
            fun hm ↦ hA'y ((hmatch_iff y).mp hm).1
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hA'y]; simp
      calc ((ps.blockMod A' : ℂ) ^ d * (pureMod ps B' : ℂ) ^ d) *
            ∑ y ∈ hf.toFinset, Set.indicator {z | matchesBlock ps (A' ∪ B') g₀ g z} f y *
              iwKernel d R (fun i ↦ x i - (y i : ℝ))
          = ((ps.blockMod A' : ℂ) ^ d) *
            ∑ y ∈ hf.toFinset, ((pureMod ps B' : ℂ) ^ d) *
              (Set.indicator {z | matchesBlock ps (A' ∪ B') g₀ g z} f y *
                iwKernel d R (fun i ↦ x i - (y i : ℝ))) := by
              rw [mul_assoc, Finset.mul_sum]
        _ = ((ps.blockMod A' : ℂ) ^ d) *
            ∑ y ∈ hf.toFinset, ∑ θ ∈ unitFracSet d (pureMod ps B'),
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
                (Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                  iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ))) := by
              rw [Finset.sum_congr rfl hterm_y]
        _ = _ := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ ↦ ?_
              rw [← Finset.mul_sum]; ring
    have hinner : ∀ B' ∈ B.powerset,
        (∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) *
            resContFunc ps (A' ∪ B') (iwBump d R) f g₀ g x) =
        ∑ T ∈ B'.powerset, ∑ θ ∈ pureFreqs d ps T,
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) * C_coeff θ := by
      intro B' hB'
      have hB'P : B' ⊆ ps.P := (Finset.mem_powerset.mp hB').trans hBP
      have h1 : (∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) *
            resContFunc ps (A' ∪ B') (iwBump d R) f g₀ g x) =
          ∑ θ ∈ unitFracSet d (pureMod ps B'),
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) * C_coeff θ := by
        have hstep : (∑ A' ∈ A.powerset, ((-1 : ℂ) ^ (A.card - A'.card)) *
              resContFunc ps (A' ∪ B') (iwBump d R) f g₀ g x) =
            ∑ A' ∈ A.powerset, ∑ θ ∈ unitFracSet d (pureMod ps B'),
              ((-1 : ℂ) ^ (A.card - A'.card)) *
                (Complex.exp (-2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) *
                  (((ps.blockMod A' : ℂ) ^ d) * ∑ y ∈ hf.toFinset,
                    Set.indicator {z | matchesBlock ps A' g₀ gA z} f y *
                      iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ∑ i : Fin d, (y i : ℂ) * (θ i : ℂ)))) :=
          Finset.sum_congr rfl fun A' hA' ↦ by rw [hres_exp B' hB' A' hA', Finset.mul_sum]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        dsimp only [C_coeff]
        rw [Finset.mul_sum (s := A.powerset)]
        refine Finset.sum_congr rfl fun A' _ ↦ by ring
      rw [h1, unitFracSet_pureMod_eq_biUnion ps hB'P, Finset.sum_biUnion]
      intro T₁ hT₁ T₂ hT₂ hne
      exact disjoint_pureFreqs ((Finset.mem_powerset.mp hT₁).trans hB'P)
        ((Finset.mem_powerset.mp hT₂).trans hB'P) hne
    rw [Finset.sum_congr rfl fun B' hB' ↦ by rw [hinner B' hB', Finset.mul_sum]]
    let G : Finset ℕ → ℂ := fun T ↦ ∑ θ ∈ pureFreqs d ps T,
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ i : ℂ)) * C_coeff θ
    change (∑ B' ∈ B.powerset,
      ∑ T ∈ B'.powerset, ((-1 : ℂ) ^ (B.card - B'.card)) * G T) = G B
    have hswap :
        (∑ B' ∈ B.powerset, ∑ T ∈ B'.powerset, ((-1 : ℂ) ^ (B.card - B'.card)) * G T) =
        ∑ T ∈ B.powerset,
          (∑ B' ∈ B.powerset.filter (fun B' ↦ T ⊆ B'),
            ((-1 : ℂ) ^ (B.card - B'.card))) * G T := by
      have h1 : ∀ B' ∈ B.powerset,
          (∑ T ∈ B'.powerset, ((-1 : ℂ) ^ (B.card - B'.card)) * G T) =
          ∑ T ∈ B.powerset,
            if T ⊆ B' then ((-1 : ℂ) ^ (B.card - B'.card)) * G T else 0 := by
        intro B' hB'
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hB'), h⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_mul]
    rw [hswap, Finset.sum_eq_single B]
    · have hfilt : B.powerset.filter (fun B' ↦ B ⊆ B') = {B} := by
        ext B'; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
          fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    · intro T hTB hne
      have hTsub : T ⊆ B := Finset.mem_powerset.mp hTB
      have hne_sdiff : (B \ T).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hBT; exact hne (Finset.Subset.antisymm hTsub hBT)
      have hbij : (B \ T).powerset.image (fun U ↦ T ∪ U) =
          B.powerset.filter (fun B' ↦ T ⊆ B') := by
        ext B'; simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
        constructor
        · rintro ⟨U, hU, rfl⟩
          exact ⟨Finset.union_subset hTsub (hU.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩
        · rintro ⟨hB'B, hTB'⟩
          exact ⟨B' \ T, Finset.sdiff_subset_sdiff hB'B le_rfl,
            Finset.union_sdiff_of_subset hTB'⟩
      have hinj_U : Set.InjOn (fun U ↦ T ∪ U) ((B \ T).powerset : Set (Finset ℕ)) := by
        intro U₁ h₁ U₂ h₂ hEq
        have hd₁ : Disjoint T U₁ :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp h₁)
        have hd₂ : Disjoint T U₂ :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp h₂)
        have h1 : (T ∪ U₁) \ T = U₁ := Finset.union_sdiff_cancel_left hd₁
        have h2 : (T ∪ U₂) \ T = U₂ := Finset.union_sdiff_cancel_left hd₂
        dsimp only at hEq
        rw [← h1, hEq, h2]
      have hzero :
          (∑ B' ∈ B.powerset.filter (fun B' ↦ T ⊆ B'),
            ((-1 : ℂ) ^ (B.card - B'.card))) = 0 := by
        rw [← hbij, Finset.sum_image hinj_U]
        have hpow_u : ∀ U ∈ (B \ T).powerset,
            ((-1 : ℂ) ^ (B.card - (T ∪ U).card)) =
              ((-1 : ℂ) ^ ((B \ T).card - U.card)) := fun U hU ↦ by
          have hd : Disjoint T U := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
          rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hTsub]
          have h1 : T.card ≤ B.card := Finset.card_le_card hTsub
          congr 1; omega
        rw [Finset.sum_congr rfl hpow_u]
        have hbin :
            (∑ U ∈ (B \ T).powerset,
              ((-1 : ℂ) ^ ((B \ T).card - U.card)) * (1 : ℂ) ^ U.card) =
            ((1 : ℂ) + (-1 : ℂ)) ^ (B \ T).card := by
          rw [add_pow, Finset.sum_powerset]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2],
            Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
        have h0 : ((1 : ℂ) + (-1 : ℂ)) ^ (B \ T).card = 0 := by
          rw [add_neg_cancel, zero_pow hne_sdiff.card_pos.ne']
        simpa using hbin.trans h0
      rw [hzero, zero_mul]
    · intro habs; exact absurd (Finset.mem_powerset.mpr le_rfl) habs
  -- Average `‖...‖²` over `(p : B) → PrimeRes d ps p.1` via `crtPrimeEquiv`.
  change (Fintype.card ((p : B) → PrimeRes d ps p.1) : ℝ)⁻¹ *
      ∑ gB : (p : B) → PrimeRes d ps p.1,
        ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀
          (fun p ↦ if h : p ∈ B then gB ⟨p, h⟩ else gA p) x‖ ^ 2 = _
  have hcard_eq : (Fintype.card ((p : B) → PrimeRes d ps p.1) : ℝ) = (QB : ℝ) ^ d := by
    have hnat : Fintype.card ((p : B) → PrimeRes d ps p.1) = QB ^ d := by
      rw [← Fintype.card_congr (crtPrimeEquiv ps hBP)]
      dsimp only [QB]; simp [Fintype.card_pi, Fintype.card_fin]
    exact_mod_cast hnat
  rw [hcard_eq, ← (crtPrimeEquiv ps hBP).sum_comp]
  have hsum_eq :
      (∑ rB : Fin d → Fin QB,
          ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀
            (fun p ↦ if h : p ∈ B then crtPrimeEquiv ps hBP rB ⟨p, h⟩ else gA p) x‖ ^ 2) =
      (QB : ℝ) ^ d * ∑ θ ∈ pureFreqs d ps B, ‖C_coeff θ‖ ^ 2 := by
    let gOf : (Fin d → Fin QB) → ∀ p, PrimeRes d ps p :=
      fun rB p ↦ if h : p ∈ B then crtPrimeEquiv ps hBP rB ⟨p, h⟩ else gA p
    have hcast :
        (((∑ rB : Fin d → Fin QB,
            ‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ (gOf rB) x‖ ^ 2) : ℝ) : ℂ) =
        (((QB : ℝ) ^ d * ∑ θ ∈ pureFreqs d ps B, ‖C_coeff θ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hsq_exp : ∀ rB : Fin d → Fin QB,
          ((‖blockContFunc ps (A ∪ B) (iwBump d R) f g₀ (gOf rB) x‖ : ℂ) ^ 2) =
          ∑ θ₁ ∈ pureFreqs d ps B, ∑ θ₂ ∈ pureFreqs d ps B,
            (starRingEnd ℂ (C_coeff θ₁) * C_coeff θ₂) *
              Complex.exp (2 * Real.pi * Complex.I *
                ∑ i : Fin d, ((rB i : ℕ) : ℂ) * ((θ₁ i : ℂ) - (θ₂ i : ℂ))) := by
        intro rB
        rw [hblock_eq rB, ← Complex.conj_mul', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ₂ _ ↦ ?_
        rw [map_mul, ← Complex.exp_conj]
        have hconj_exp :
            (starRingEnd ℂ) (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ₁ i : ℂ)) =
            2 * Real.pi * Complex.I * ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ₁ i : ℂ) := by
          simp only [map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal,
            Complex.conj_I, map_sum]
          have hrat : ∀ i : Fin d,
              (starRingEnd ℂ) (θ₁ i : ℂ) = (θ₁ i : ℂ) := fun i ↦ by
            rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
          simp_rw [hrat]; ring
        rw [hconj_exp]
        have hmul_e :
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ₁ i : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * (θ₂ i : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((rB i : ℕ) : ℂ) * ((θ₁ i : ℂ) - (θ₂ i : ℂ))) := by
          rw [← Complex.exp_add]; congr 1
          simp only [mul_sub, Finset.sum_sub_distrib]; ring
        linear_combination (starRingEnd ℂ (C_coeff θ₁) * C_coeff θ₂) * hmul_e
      simp_rw [hsq_exp]
      rw [Finset.sum_comm]
      calc ∑ θ₁ ∈ pureFreqs d ps B, ∑ rB : Fin d → Fin QB,
              ∑ θ₂ ∈ pureFreqs d ps B,
                (starRingEnd ℂ (C_coeff θ₁) * C_coeff θ₂) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ∑ i : Fin d, ((rB i : ℕ) : ℂ) * ((θ₁ i : ℂ) - (θ₂ i : ℂ)))
          = ∑ θ₁ ∈ pureFreqs d ps B, ∑ θ₂ ∈ pureFreqs d ps B,
              (starRingEnd ℂ (C_coeff θ₁) * C_coeff θ₂) *
                ∑ rB : Fin d → Fin QB, Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, ((rB i : ℕ) : ℂ) * ((θ₁ i : ℂ) - (θ₂ i : ℂ))) := by
              refine Finset.sum_congr rfl fun θ₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun θ₂ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ θ₁ ∈ pureFreqs d ps B,
              ((QB : ℂ) ^ d) * ((‖C_coeff θ₁‖ : ℂ) ^ 2) := by
              refine Finset.sum_congr rfl fun θ₁ hθ₁ ↦ ?_
              rw [Finset.sum_eq_single θ₁]
              · have h1 := sum_fin_exp_unitFrac_eq hQB_pos (Finset.mem_filter.mp hθ₁).1
                  (Finset.mem_filter.mp hθ₁).1
                rw [h1]; simp only [↓reduceIte]; rw [Complex.conj_mul', mul_comm]
              · intro θ₂ hθ₂ hne
                have h2 := sum_fin_exp_unitFrac_eq hQB_pos (Finset.mem_filter.mp hθ₂).1
                  (Finset.mem_filter.mp hθ₁).1
                rw [h2]; simp only [hne, ↓reduceIte, mul_zero]
              · intro habs; exact absurd hθ₁ habs
        _ = ((QB : ℂ) ^ d) * ∑ θ₁ ∈ pureFreqs d ps B, ((‖C_coeff θ₁‖ : ℂ) ^ 2) :=
              (Finset.mul_sum _ _ _).symm
    exact Complex.ofReal_injective hcast
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr hQB_pos.ne')),
    one_mul]

end

end MeasureTheory.IonescuWainger
