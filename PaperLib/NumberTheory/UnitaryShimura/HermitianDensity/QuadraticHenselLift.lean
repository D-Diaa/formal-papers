module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianDensity.HenselTowerLift

/-!
# Quadratic Order Hensel Lifting, Hermitian Matrix Counts, and Ramified Towers

Formalizes Hermitian and skew-Hermitian matrix cardinalities over quadratic order quotients,
smooth odd-prime Hensel lifting and density stabilization for $\sigma_{t, \nu}$-Hermitian forms,
and persistent ramified norm obstruction across prime-power towers, following Shimura (1997,
Section 19.2-19.4) and Kudla and Rallis (1988, Section 2).

All results are proved under standard Lean axioms.

## Main declarations

- `UnitaryShimura.HenselHermitianDensity.card_hermitian_quadQuotient`
- `UnitaryShimura.HenselHermitianDensity.quadLocalDensity`
- `UnitaryShimura.HenselHermitianDensity.quadGramRepCount_hensel_step`
- `UnitaryShimura.HenselHermitianDensity.quadLocalDensity_eq_level_one`
- `UnitaryShimura.HenselHermitianDensity.ramified_tower_empty_all_levels`

## Source correspondence

- G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, AMS, Section 19.2-19.4 (`\label{sec:hhd-quadratic-hensel-lift}`).
- S. S. Kudla and S. Rallis (1988), *On the Weil-Siegel formula*, *J. Reine Angew. Math.* 387,
  1-68, Section 2.
-/

@[expose] public section
noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

/-! ### 1. Exact Cardinality of Hermitian and Skew-Hermitian Matrices -/

/-- Involutive additive map anti-commuting with `quadConj` when `2 * u₂ = 1`. -/
private def quadAntiConj {t ν : ℤ} {N : ℕ} (u₂ : ZMod N) (x : QuadQuotient t ν N) :
    QuadQuotient t ν N :=
  let c := x.re + u₂ * (t : ZMod N) * x.im
  ⟨x.im - u₂ * (t : ZMod N) * c, c⟩

private lemma quadAntiConj_involutive {t ν : ℤ} {N : ℕ} (u₂ : ZMod N) :
    Function.Involutive (quadAntiConj (t := t) (ν := ν) u₂) := by
  intro x
  ext
  · dsimp only [quadAntiConj]
    ring
  · dsimp only [quadAntiConj]
    ring

private lemma quadConj_quadAntiConj {t ν : ℤ} {N : ℕ} {u₂ : ZMod N}
    (hu₂ : 2 * u₂ = 1) (x : QuadQuotient t ν N) :
    quadConj t ν N (quadAntiConj u₂ x) = -quadAntiConj u₂ (quadConj t ν N x) := by
  have h1m : 1 - u₂ = u₂ := by
    calc
      1 - u₂ = 2 * u₂ - u₂ := by rw [hu₂]
      _ = u₂ := by ring
  ext
  · dsimp only [quadAntiConj, quadConj_re, quadQuotient_neg_re]
    calc
      x.im - u₂ * (t : ZMod N) * (x.re + u₂ * (t : ZMod N) * x.im) +
          (t : ZMod N) * (x.re + u₂ * (t : ZMod N) * x.im)
          = x.im + (1 - u₂) * (t : ZMod N) * (x.re + u₂ * (t : ZMod N) * x.im) := by ring
      _ = x.im + u₂ * (t : ZMod N) * (x.re + u₂ * (t : ZMod N) * x.im) := by rw [h1m]
      _ = -(-x.im - u₂ * (t : ZMod N) *
            (x.re + (1 - u₂) * (t : ZMod N) * x.im)) := by
          rw [h1m]
          ring
      _ = -(-x.im - u₂ * (t : ZMod N) *
            (x.re + (t : ZMod N) * x.im + u₂ * (t : ZMod N) * (-x.im))) := by ring
  · dsimp only [quadAntiConj, quadConj_re, quadConj_im, quadQuotient_neg_im]
    calc
      -(x.re + u₂ * (t : ZMod N) * x.im)
          = -(x.re + (1 - u₂) * (t : ZMod N) * x.im) := by rw [h1m]
      _ = -(x.re + (t : ZMod N) * x.im + u₂ * (t : ZMod N) * (-x.im)) := by ring

/-- Exact cardinality `N^{m^2}` of both `σ`-Hermitian and `σ`-skew-Hermitian `m × m` matrices
over `QuadQuotient t ν N` whenever `2` is invertible in `ZMod N`. -/
theorem card_hermitian_quadQuotient (t ν : ℤ) (N m : ℕ) [NeZero N]
    {u₂ : ZMod N} (hu₂ : 2 * u₂ = 1) :
    (Finset.univ.filter (fun H : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
        sesquilinearAdjoint (quadConj t ν N) H = H)).card = N ^ (m * m) ∧
      (Finset.univ.filter (fun W : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) =>
        sesquilinearAdjoint (quadConj t ν N) W = -W)).card = N ^ (m * m) := by
  set σ := quadConj t ν N
  let hermSet := Finset.univ.filter
    (fun H : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) => sesquilinearAdjoint σ H = H)
  let skewSet := Finset.univ.filter
    (fun W : Matrix (Fin m) (Fin m) (QuadQuotient t ν N) => sesquilinearAdjoint σ W = -W)
  have heq_card : hermSet.card = skewSet.card := by
    refine Finset.card_bij
      (fun H _ => Matrix.of (fun i j => quadAntiConj u₂ (H i j))) ?_ ?_ ?_
    · intro H hH
      rw [Finset.mem_filter] at hH ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Matrix.ext
      intro i j
      have hent := congrFun (congrFun hH.2 i) j
      simp only [sesquilinearAdjoint_apply] at hent
      simp only [σ, sesquilinearAdjoint_apply, Matrix.of_apply, Matrix.neg_apply,
        quadConj_quadAntiConj hu₂, hent]
    · intro H₁ _ H₂ _ h
      apply Matrix.ext
      intro i j
      exact (quadAntiConj_involutive u₂).injective (congrFun (congrFun h i) j)
    · intro W hW
      rw [Finset.mem_filter] at hW
      let H := Matrix.of (fun i j => quadAntiConj u₂ (W i j))
      have hanti_neg : ∀ x : QuadQuotient t ν N, quadAntiConj u₂ (-x) = -quadAntiConj u₂ x := by
        intro x
        ext
        · dsimp only [quadAntiConj, quadQuotient_neg_re, quadQuotient_neg_im]
          ring
        · dsimp only [quadAntiConj, quadQuotient_neg_re, quadQuotient_neg_im]
          ring
      refine ⟨H, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Matrix.ext
        intro i j
        have hent := congrFun (congrFun hW.2 i) j
        simp only [sesquilinearAdjoint_apply, Matrix.neg_apply] at hent
        simp only [H, σ, sesquilinearAdjoint_apply,
          Matrix.of_apply, quadConj_quadAntiConj hu₂, hent, hanti_neg, neg_neg]
      · apply Matrix.ext
        intro i j
        exact quadAntiConj_involutive u₂ (W i j)
  let c₂ : QuadQuotient t ν N := quadScalar t ν N u₂
  have hc₂_two : c₂ + c₂ = 1 := by
    apply QuadQuotient.ext
    · change u₂ + u₂ = 1
      calc
        u₂ + u₂ = 2 * u₂ := by ring
        _ = 1 := hu₂
    · simp [c₂]
  have hc₂_fix : σ c₂ = c₂ := quadConj_quadScalar t ν N u₂
  have hprod_card : hermSet.card * skewSet.card =
      (N ^ (m * m)) * (N ^ (m * m)) := by
    have hmat_card : Fintype.card (Matrix (Fin m) (Fin m) (QuadQuotient t ν N)) =
        (N ^ (m * m)) * (N ^ (m * m)) := by
      change Fintype.card (Fin m → Fin m → QuadQuotient t ν N) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        card_quadQuotient, ← pow_mul, sq, mul_pow]
    rw [← hmat_card, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun HW _ => HW.1 + HW.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro HW₁ h₁ HW₂ h₂ hsum
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at h₁ h₂
      have hadj : sesquilinearAdjoint σ (HW₁.1 + HW₁.2) =
          sesquilinearAdjoint σ (HW₂.1 + HW₂.2) := congrArg (sesquilinearAdjoint σ) hsum
      rw [sesquilinearAdjoint_add, sesquilinearAdjoint_add, h₁.1.2, h₁.2.2,
        h₂.1.2, h₂.2.2] at hadj
      have h2H : (c₂ + c₂) • HW₁.1 = (c₂ + c₂) • HW₂.1 := by
        have hadd := congrArg₂ (· + ·) hsum hadj
        have hl : HW₁.1 + HW₁.2 + (HW₁.1 + -HW₁.2) = (1 + 1 : QuadQuotient t ν N) • HW₁.1 := by
          rw [add_smul, one_smul]
          abel
        have hr : HW₂.1 + HW₂.2 + (HW₂.1 + -HW₂.2) = (1 + 1 : QuadQuotient t ν N) • HW₂.1 := by
          rw [add_smul, one_smul]
          abel
        rw [hl, hr] at hadd
        have hc_smul : c₂ • ((1 + 1 : QuadQuotient t ν N) • HW₁.1) =
            c₂ • ((1 + 1 : QuadQuotient t ν N) • HW₂.1) := congrArg (fun M => c₂ • M) hadd
        rwa [smul_smul, smul_smul, mul_add, mul_one] at hc_smul
      rw [hc₂_two, one_smul, one_smul] at h2H
      have hW : HW₁.2 = HW₂.2 := by
        rw [h2H] at hsum
        exact add_left_cancel hsum
      exact Prod.ext h2H hW
    · intro M _
      let H := c₂ • (M + sesquilinearAdjoint σ M)
      let W := c₂ • (M - sesquilinearAdjoint σ M)
      have hH : sesquilinearAdjoint σ H = H := by
        have hinv := sesquilinearAdjoint_involutive (quadConj_involutive t ν N) M
        apply Matrix.ext
        intro i j
        simp only [H, sesquilinearAdjoint_apply, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul, map_mul, map_add, hc₂_fix]
        have hent := congrFun (congrFun hinv i) j
        simp only [sesquilinearAdjoint_apply] at hent
        rw [hent, add_comm]
      have hW : sesquilinearAdjoint σ W = -W := by
        have hinv := sesquilinearAdjoint_involutive (quadConj_involutive t ν N) M
        apply Matrix.ext
        intro i j
        simp only [W, sesquilinearAdjoint_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.neg_apply, smul_eq_mul, map_mul, map_sub, hc₂_fix]
        have hent := congrFun (congrFun hinv i) j
        simp only [sesquilinearAdjoint_apply] at hent
        rw [hent]
        ring
      have hHW : H + W = M := by
        dsimp only [H, W]
        calc
          c₂ • (M + sesquilinearAdjoint σ M) + c₂ • (M - sesquilinearAdjoint σ M)
              = c₂ • ((M + sesquilinearAdjoint σ M) + (M - sesquilinearAdjoint σ M)) :=
                (smul_add c₂ _ _).symm
          _ = c₂ • (M + M) := by
                congr 1
                abel
          _ = (c₂ + c₂) • M := by rw [smul_add, add_smul]
          _ = M := by rw [hc₂_two, one_smul]
      exact ⟨(H, W), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩, hHW⟩
  rw [← heq_card] at hprod_card
  have hH_eq : hermSet.card = N ^ (m * m) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hprod_card (ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
    · exact absurd hprod_card (ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
  exact ⟨hH_eq, heq_card.symm.trans hH_eq⟩

/-! ### 2. Odd-Prime Quadratic Hensel Lifting and Density Stabilization -/

/-- Normalized level-`k` quadratic local representation density
`α_{p, k}^{t, ν}(S, T) = A_{p^k}(ι(S), ι(T)) / p^{k m(2n - m)}`. -/
def quadLocalDensity (t ν : ℤ) (p n m k : ℕ) [NeZero (p ^ k)]
    (S : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin m) (Fin m) ℤ) : ℚ :=
  let φ : ℤ →+* QuadQuotient t ν (p ^ k) :=
    (quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))
  (gramRepCount (quadConj t ν (p ^ k)) (S.map φ) (T.map φ) : ℚ) /
    ((p : ℚ) ^ (k * m * (2 * n - m)))

theorem quadLocalDensity_def (t ν : ℤ) (p n m k : ℕ) [NeZero (p ^ k)]
    (S : Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin m) (Fin m) ℤ) :
    quadLocalDensity t ν p n m k S T =
      (gramRepCount (quadConj t ν (p ^ k))
          (S.map ((quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))))
          (T.map ((quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k))))) : ℚ) /
        ((p : ℚ) ^ (k * m * (2 * n - m))) :=
  rfl

/-- Positivity `0 < quadLocalDensity t ν p n m k S 0` for `p ≥ 1` (producer #1). -/
theorem quadLocalDensity_zero_pos (t ν : ℤ) {p : ℕ} (hp : 0 < p) (n m k : ℕ)
    [NeZero (p ^ k)] (S : Matrix (Fin n) (Fin n) ℤ) :
    0 < quadLocalDensity t ν p n m k S 0 := by
  rw [quadLocalDensity_def]
  let φ : ℤ →+* QuadQuotient t ν (p ^ k) :=
    (quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))
  have h0 : (0 : Matrix (Fin m) (Fin m) ℤ).map φ = 0 := by
    apply Matrix.ext
    intro i j
    exact map_zero φ
  rw [h0]
  have hcnt := gramRepCount_zero_pos (quadConj t ν (p ^ k)) (m := m) (S.map φ)
  have hnum : (0 : ℚ) < (gramRepCount (quadConj t ν (p ^ k)) (S.map φ)
      (0 : Matrix (Fin m) (Fin m) _) : ℚ) := by exact_mod_cast hcnt
  have hden : (0 : ℚ) < (p : ℚ) ^ (k * m * (2 * n - m)) :=
    pow_pos (by exact_mod_cast hp) _
  exact div_pos hnum hden

/-- Positivity `0 < quadLocalDensity t ν p n n k S S` for `p ≥ 1` (producer #2). -/
theorem quadLocalDensity_self_pos (t ν : ℤ) {p : ℕ} (hp : 0 < p) (n k : ℕ)
    [NeZero (p ^ k)] (S : Matrix (Fin n) (Fin n) ℤ) :
    0 < quadLocalDensity t ν p n n k S S := by
  rw [quadLocalDensity_def]
  let φ : ℤ →+* QuadQuotient t ν (p ^ k) :=
    (quadScalar t ν (p ^ k)).comp (Int.castRingHom (ZMod (p ^ k)))
  have hcnt := gramRepCount_self_pos (quadConj t ν (p ^ k)) (S.map φ)
  have hnum : (0 : ℚ) < (gramRepCount (quadConj t ν (p ^ k)) (S.map φ) (S.map φ) : ℚ) := by
    exact_mod_cast hcnt
  have hden : (0 : ℚ) < (p : ℚ) ^ (k * n * (2 * n - n)) :=
    pow_pos (by exact_mod_cast hp) _
  exact div_pos hnum hden

/-- **Smooth Odd Quadratic Hensel Step**: For odd prime `p ≠ 2`, `k ≥ 1`, and `m ≤ n`, if `S, T`
are `σ`-Hermitian and `T mod p` is invertible in `M_m(QuadQuotient t ν p)`, then
`A_{p^{k+1}}(S_{k+1}, T_{k+1}) = p^{m(2n - m)} A_{p^k}(S_k, T_k)`. -/
theorem quadGramRepCount_hensel_step {t ν : ℤ} {p k n m : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hmn : m ≤ n)
    {S_next : Matrix (Fin n) (Fin n) (QuadQuotient t ν (p ^ (k + 1)))}
    {T_next : Matrix (Fin m) (Fin m) (QuadQuotient t ν (p ^ (k + 1)))}
    (hS : IsSigmaHermitian (quadConj t ν (p ^ (k + 1))) S_next)
    (hT : IsSigmaHermitian (quadConj t ν (p ^ (k + 1))) T_next)
    (hT_unit : IsUnit (T_next.map (quadReduce t ν (dvd_pow_self p (by omega))))) :
    let hdvd_k : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    let S_cur := S_next.map (quadReduce t ν hdvd_k)
    let T_cur := T_next.map (quadReduce t ν hdvd_k)
    gramRepCount (quadConj t ν (p ^ (k + 1))) S_next T_next =
      p ^ (m * (2 * n - m)) * gramRepCount (quadConj t ν (p ^ k)) S_cur T_cur := by
  intro hdvd_k S_cur T_cur
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  let u₂ : ZMod p := (2 : ZMod p)⁻¹
  have hu₂ : 2 * u₂ = 1 := mul_inv_cancel₀ h2_ne
  let hdvd_p : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
  let hdvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
  let π_k := quadReduce t ν hdvd_k
  let π_p := quadReduce t ν hdvd_p
  let π_kp := quadReduce t ν hdvd_pk
  have hcomp_π : ∀ x : QuadQuotient t ν (p ^ (k + 1)), π_kp (π_k x) = π_p x := by
    intro x
    have hhom : (ZMod.castHom hdvd_pk (ZMod p)).comp (ZMod.castHom hdvd_k (ZMod (p ^ k))) =
        ZMod.castHom hdvd_p (ZMod p) := Subsingleton.elim _ _
    apply QuadQuotient.ext
    · exact congrFun (congrArg DFunLike.coe hhom) x.re
    · exact congrFun (congrArg DFunLike.coe hhom) x.im
  let qLift : QuadQuotient t ν (p ^ k) → QuadQuotient t ν p → QuadQuotient t ν (p ^ (k + 1)) :=
    fun x u => ⟨zmodFiberEquiv p k (x.re, u.re), zmodFiberEquiv p k (x.im, u.im)⟩
  let qKern : QuadQuotient t ν p → QuadQuotient t ν (p ^ (k + 1)) :=
    fun u => ⟨zmodKernelEmbed p k u.re, zmodKernelEmbed p k u.im⟩
  have hqKern_inj : Function.Injective qKern := by
    intro u₁ u₂ h
    exact QuadQuotient.ext
      (zmodKernelEmbed_injective p k (congrArg QuadQuotient.re h))
      (zmodKernelEmbed_injective p k (congrArg QuadQuotient.im h))
  have hqKern_zero : qKern 0 = 0 :=
    QuadQuotient.ext (zmodKernelEmbed_zero p k) (zmodKernelEmbed_zero p k)
  have hqKern_add : ∀ u₁ u₂, qKern (u₁ + u₂) = qKern u₁ + qKern u₂ := fun u₁ u₂ =>
    QuadQuotient.ext (zmodKernelEmbed_add p k u₁.re u₂.re)
      (zmodKernelEmbed_add p k u₁.im u₂.im)
  have hqKern_conj : ∀ u, quadConj t ν (p ^ (k + 1)) (qKern u) =
      qKern (quadConj t ν p u) := by
    intro u
    have ht : ((t : ZMod (p ^ (k + 1)))) * zmodKernelEmbed p k u.im =
        zmodKernelEmbed p k ((t : ZMod p) * u.im) := by
      rw [zmodKernelEmbed_mul_left p hk]
      congr 1
      rw [map_intCast]
    apply QuadQuotient.ext
    · simp only [qKern, quadConj_re]
      rw [ht, ← zmodKernelEmbed_add]
    · simp only [qKern, quadConj_im]
      rw [← zmodKernelEmbed_neg]
  have hqKern_mul_left : ∀ (a : QuadQuotient t ν (p ^ (k + 1))) (u : QuadQuotient t ν p),
      a * qKern u = qKern (π_p a * u) := by
    intro a u
    apply QuadQuotient.ext
    · simp only [qKern, quadQuotient_mul_re, π_p, quadReduce_def]
      have h1 := zmodKernelEmbed_mul_left p hk a.re u.re
      have h2 : (ν : ZMod (p ^ (k + 1))) * a.im * zmodKernelEmbed p k u.im =
          zmodKernelEmbed p k ((ν : ZMod p) * (ZMod.castHom hdvd_p (ZMod p) a.im) * u.im) := by
        rw [zmodKernelEmbed_mul_left p hk]
        congr 1
        rw [map_mul, map_intCast]
      rw [h1, h2, sub_eq_add_neg, ← zmodKernelEmbed_neg, ← zmodKernelEmbed_add, ← sub_eq_add_neg]
    · simp only [qKern, quadQuotient_mul_im, π_p, quadReduce_def]
      have h1 := zmodKernelEmbed_mul_left p hk a.re u.im
      have h2 := zmodKernelEmbed_mul_left p hk a.im u.re
      have h3 : (t : ZMod (p ^ (k + 1))) * a.im * zmodKernelEmbed p k u.im =
          zmodKernelEmbed p k ((t : ZMod p) * (ZMod.castHom hdvd_p (ZMod p) a.im) * u.im) := by
        rw [zmodKernelEmbed_mul_left p hk]
        congr 1
        rw [map_mul, map_intCast]
      rw [h1, h2, h3, ← zmodKernelEmbed_add, ← zmodKernelEmbed_add]
  have hqKern_mul_kern : ∀ u₁ u₂ : QuadQuotient t ν p, qKern u₁ * qKern u₂ = 0 := by
    intro u₁ u₂
    apply QuadQuotient.ext
    · simp only [qKern, quadQuotient_mul_re, quadQuotient_zero_re]
      rw [zmodKernelEmbed_mul_kernel hk, mul_assoc, zmodKernelEmbed_mul_kernel hk, mul_zero,
        sub_zero]
    · simp only [qKern, quadQuotient_mul_im, quadQuotient_zero_im]
      rw [zmodKernelEmbed_mul_kernel hk, zmodKernelEmbed_mul_kernel hk, mul_assoc,
        zmodKernelEmbed_mul_kernel hk, mul_zero, add_zero, add_zero]
  let liftMat : Matrix (Fin n) (Fin m) (QuadQuotient t ν (p ^ k)) →
      Matrix (Fin n) (Fin m) (QuadQuotient t ν p) →
      Matrix (Fin n) (Fin m) (QuadQuotient t ν (p ^ (k + 1))) :=
    fun X U => Matrix.of (fun i j => qLift (X i j) (U i j))
  have hfiber_card : ∀ X ∈ gramRepFinset (quadConj t ν (p ^ k)) S_cur T_cur,
      (Finset.univ.filter (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) =>
        liftMat X U ∈ gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next)).card =
        p ^ (m * (2 * n - m)) := by
    intro X hX
    rw [mem_gramRepFinset_iff] at hX
    let X₀ : Matrix (Fin n) (Fin m) (QuadQuotient t ν (p ^ (k + 1))) := liftMat X 0
    have hredX : X₀.map π_k = X := by
      apply Matrix.ext
      intro i j
      exact QuadQuotient.ext
        (castHom_zmodFiberEquiv p k (X i j).re 0)
        (castHom_zmodFiberEquiv p k (X i j).im 0)
    let E_raw := sesquilinearGram (quadConj t ν (p ^ (k + 1))) S_next X₀ - T_next
    have hE_herm_next : IsSigmaHermitian (quadConj t ν (p ^ (k + 1))) E_raw :=
      (isSigmaHermitian_sesquilinearGram (quadConj_involutive t ν _) hS X₀).sub hT
    have hE_zero_k : E_raw.map π_k = 0 := by
      rw [Matrix.map_sub π_k (map_sub π_k),
        sesquilinearGram_map_ringHom π_k (quadReduce_conj t ν hdvd_k), hredX, hX, sub_self]
    let E_bar : Matrix (Fin m) (Fin m) (QuadQuotient t ν p) :=
      Matrix.of (fun a b =>
        ⟨((zmodFiberEquiv p k).symm (E_raw a b).re).2,
          ((zmodFiberEquiv p k).symm (E_raw a b).im).2⟩)
    have hE_eq : ∀ a b, E_raw a b = qKern (E_bar a b) := by
      intro a b
      have hz := congrFun (congrFun hE_zero_k a) b
      exact QuadQuotient.ext
        (eq_zmodKernelEmbed_of_castHom_eq_zero (congrArg QuadQuotient.re hz))
        (eq_zmodKernelEmbed_of_castHom_eq_zero (congrArg QuadQuotient.im hz))
    have hE_bar_herm : IsSigmaHermitian (quadConj t ν p) E_bar := by
      rw [isSigmaHermitian_iff]
      apply Matrix.ext
      intro a b
      apply hqKern_inj
      simp only [sesquilinearAdjoint_apply]
      rw [← hqKern_conj, ← hE_eq b a, ← hE_eq a b]
      have hent := congrFun (congrFun ((isSigmaHermitian_iff _ _).mp hE_herm_next) a) b
      simpa [sesquilinearAdjoint_apply] using hent
    let X_bar := X₀.map π_p
    let S_bar := S_next.map π_p
    let T_bar := T_next.map π_p
    have hbar_gram : sesquilinearAdjoint (quadConj t ν p) X_bar * S_bar * X_bar = T_bar := by
      have hp_eq := congrArg (fun M => M.map π_kp) hX
      rw [sesquilinearGram_map_ringHom π_kp (quadReduce_conj t ν hdvd_pk)] at hp_eq
      have hXb : X.map π_kp = X_bar := by
        rw [← hredX]
        apply Matrix.ext
        intro i j
        exact hcomp_π (X₀ i j)
      have hSb : S_cur.map π_kp = S_bar := by
        apply Matrix.ext
        intro i j
        exact hcomp_π (S_next i j)
      have hTb : T_cur.map π_kp = T_bar := by
        apply Matrix.ext
        intro i j
        exact hcomp_π (T_next i j)
      rw [hXb, hSb, hTb] at hp_eq
      rwa [← sesquilinearGram_def]
    let L := sesquilinearAdjoint (quadConj t ν p) X_bar * S_bar
    have heq_lin : ∀ U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p),
        liftMat X U ∈ gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next ↔
          L * U + sesquilinearAdjoint (quadConj t ν p) (L * U) = -E_bar := by
      intro U
      rw [mem_gramRepFinset_iff, ← sub_eq_zero]
      let K : Matrix (Fin n) (Fin m) (QuadQuotient t ν (p ^ (k + 1))) :=
        Matrix.of (fun i j => qKern (U i j))
      have hdecomp : liftMat X U = X₀ + K := by
        apply Matrix.ext
        intro i j
        exact QuadQuotient.ext
          (by simp [liftMat, X₀, K, qLift, qKern, zmodFiberEquiv_eq_add_kernel])
          (by simp [liftMat, X₀, K, qLift, qKern, zmodFiberEquiv_eq_add_kernel])
      rw [hdecomp, sesquilinearGram_add_eq (quadConj_involutive t ν _) hS X₀ K]
      have hKquad : sesquilinearGram (quadConj t ν (p ^ (k + 1))) S_next K = 0 := by
        apply Matrix.ext
        intro a b
        simp only [sesquilinearGram_def, Matrix.mul_apply, sesquilinearAdjoint_apply,
          K, Matrix.of_apply, Matrix.zero_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun c _ => ?_))
        rw [hqKern_conj, mul_comm (qKern _) (S_next c r), hqKern_mul_left (S_next c r),
          hqKern_mul_kern]
      have hKlin : ∀ a b,
          (sesquilinearAdjoint (quadConj t ν (p ^ (k + 1))) X₀ * S_next * K) a b =
            qKern ((L * U) a b) := by
        intro a b
        have hsum_emb : ∀ (s : Finset (Fin n)) (f : Fin n → QuadQuotient t ν p),
            (∑ r ∈ s, qKern (f r)) = qKern (∑ r ∈ s, f r) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp [hqKern_zero]
          | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, ih, hqKern_add]
        simp only [Matrix.mul_apply, sesquilinearAdjoint_apply, K, Matrix.of_apply]
        have hstep : ∀ r : Fin n,
            (∑ c : Fin n, quadConj t ν (p ^ (k + 1)) (X₀ c a) * S_next c r) * qKern (U r b) =
              qKern (L a r * U r b) := by
          intro r
          rw [hqKern_mul_left]
          congr 1
          simp only [L, Matrix.mul_apply, sesquilinearAdjoint_apply, map_sum, map_mul]
          congr 1
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [quadReduce_conj]
          rfl
        simp_rw [hstep]
        exact hsum_emb Finset.univ _
      rw [hKquad, add_zero]
      have hsub_eq : sesquilinearGram (quadConj t ν (p ^ (k + 1))) S_next X₀ +
            sesquilinearJacobian (quadConj t ν (p ^ (k + 1))) S_next X₀ K - T_next =
          E_raw + sesquilinearJacobian (quadConj t ν (p ^ (k + 1))) S_next X₀ K := by
        dsimp only [E_raw]
        abel
      rw [hsub_eq]
      constructor
      · intro hzero
        apply Matrix.ext
        intro a b
        have hent := congrFun (congrFun hzero a) b
        simp only [Matrix.add_apply, sesquilinearJacobian_def, sesquilinearAdjoint_apply,
          Matrix.zero_apply] at hent
        rw [hE_eq a b, hKlin a b, hKlin b a, hqKern_conj, ← hqKern_add, ← hqKern_add,
          ← hqKern_zero] at hent
        have hinj := hqKern_inj hent
        calc
          ((L * U) a b + quadConj t ν p ((L * U) b a))
              = (E_bar a b + ((L * U) a b + quadConj t ν p ((L * U) b a))) - E_bar a b := by
                abel
          _ = 0 - E_bar a b := by rw [hinj]
          _ = (-E_bar) a b := by simp
      · intro hsol
        apply Matrix.ext
        intro a b
        simp only [Matrix.add_apply, sesquilinearJacobian_def, sesquilinearAdjoint_apply,
          Matrix.zero_apply]
        rw [hE_eq a b, hKlin a b, hKlin b a, hqKern_conj, ← hqKern_add, ← hqKern_add,
          ← hqKern_zero]
        congr 1
        have hent := congrFun (congrFun hsol a) b
        simp only [Matrix.add_apply, sesquilinearAdjoint_apply, Matrix.neg_apply] at hent
        rw [hent, add_neg_cancel]
    let Tu := hT_unit.unit
    let Rinv : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) := X_bar * (Tu⁻¹).val
    have hLR : L * Rinv = 1 := by
      dsimp only [L, Rinv]
      rw [← Matrix.mul_assoc, hbar_gram]
      exact Units.mul_inv Tu
    let Zset := Finset.univ.filter (fun Z : Matrix (Fin m) (Fin m) (QuadQuotient t ν p) =>
      Z + sesquilinearAdjoint (quadConj t ν p) Z = -E_bar)
    let c₂ : QuadQuotient t ν p := quadScalar t ν p u₂
    have hZset_card : Zset.card = p ^ (m * m) := by
      have hskew_card := (card_hermitian_quadQuotient t ν p m hu₂).2
      rw [← hskew_card]
      symm
      have hc₂_two : c₂ + c₂ = 1 := by
        apply QuadQuotient.ext
        · change u₂ + u₂ = 1
          calc
            u₂ + u₂ = 2 * u₂ := by ring
            _ = 1 := hu₂
        · simp [c₂]
      have hZ₀_sol : (-(c₂ • E_bar)) +
          sesquilinearAdjoint (quadConj t ν p) (-(c₂ • E_bar)) = -E_bar := by
        have hc₂_fix : quadConj t ν p c₂ = c₂ := quadConj_quadScalar t ν p u₂
        have hadj_c : sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar) = c₂ • E_bar := by
          have hsmul : sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar) =
              c₂ • sesquilinearAdjoint (quadConj t ν p) E_bar := by
            apply Matrix.ext
            intro i j
            simp [smul_eq_mul, map_mul, hc₂_fix]
          rw [hsmul, (isSigmaHermitian_iff _ _).mp hE_bar_herm]
        rw [sesquilinearAdjoint_neg, hadj_c, ← neg_add, ← add_smul, hc₂_two, one_smul]
      refine Finset.card_bij (fun W _ => -(c₂ • E_bar) + W) ?_ ?_ ?_
      · intro W hW
        rw [Finset.mem_filter] at hW ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [sesquilinearAdjoint_add, hW.2]
        calc
          -(c₂ • E_bar) + W + (sesquilinearAdjoint (quadConj t ν p) (-(c₂ • E_bar)) + -W)
              = -(c₂ • E_bar) + sesquilinearAdjoint (quadConj t ν p) (-(c₂ • E_bar)) := by abel
          _ = -E_bar := hZ₀_sol
      · intro W₁ _ W₂ _ h
        exact add_left_cancel h
      · intro Z hZ
        rw [Finset.mem_filter] at hZ
        refine ⟨Z + c₂ • E_bar, ?_, by abel⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [sesquilinearAdjoint_add]
        have hsum0 : (Z + c₂ • E_bar) +
            (sesquilinearAdjoint (quadConj t ν p) Z +
              sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar)) = 0 := by
          have heq1 : -(c₂ • E_bar) + sesquilinearAdjoint (quadConj t ν p) (-(c₂ • E_bar)) =
              -(c₂ • E_bar + sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar)) := by
            rw [sesquilinearAdjoint_neg, neg_add]
          rw [heq1, neg_inj] at hZ₀_sol
          calc
            (Z + c₂ • E_bar) +
                (sesquilinearAdjoint (quadConj t ν p) Z +
                  sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar))
                = (Z + sesquilinearAdjoint (quadConj t ν p) Z) +
                    (c₂ • E_bar + sesquilinearAdjoint (quadConj t ν p) (c₂ • E_bar)) := by abel
            _ = -E_bar + E_bar := by rw [hZ.2, hZ₀_sol]
            _ = 0 := neg_add_cancel E_bar
        exact eq_neg_of_add_eq_zero_right hsum0
    have hcard_Q : Fintype.card (QuadQuotient t ν p) = p ^ 2 := card_quadQuotient t ν p
    have hcard_Q_pos : 0 < Fintype.card (QuadQuotient t ν p) := by
      rw [hcard_Q]
      exact pow_pos hp_pos 2
    have hpart_Z :
        (Finset.univ.filter (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) =>
          liftMat X U ∈ gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next)).card =
          ∑ Z ∈ Zset,
            (Finset.univ.filter
              (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) => L * U = Z)).card := by
      simp_rw [heq_lin]
      rw [← Finset.card_biUnion]
      · congr 1
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Zset]
        exact ⟨fun h => ⟨L * U, h, rfl⟩, fun ⟨Z, hZ, hLU⟩ => hLU ▸ hZ⟩
      · intro Z₁ _ Z₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro U h₁ h₂
        rw [Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    rw [hpart_Z]
    have hinner : ∀ Z ∈ Zset,
        (Finset.univ.filter
          (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) => L * U = Z)).card =
          p ^ (2 * m * (n - m)) := by
      intro Z _
      rw [card_leftMul_fiber_of_rightInv hcard_Q_pos hmn hLR Z, hcard_Q, ← pow_mul]
      ring_nf
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hZset_card, ← pow_add]
    congr 1
    have hexp : m * m + 2 * m * (n - m) = m * (2 * n - m) := by
      have h2mn : m ≤ 2 * n := by omega
      zify [hmn, h2mn]
      ring
    exact hexp
  rw [gramRepCount_def, gramRepCount_def]
  have htotal : (gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next).card =
      ∑ X ∈ gramRepFinset (quadConj t ν (p ^ k)) S_cur T_cur,
        (Finset.univ.filter (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) =>
          liftMat X U ∈ gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next)).card := by
    let pairs := (gramRepFinset (quadConj t ν (p ^ k)) S_cur T_cur).biUnion
      (fun X => (Finset.univ.filter (fun U : Matrix (Fin n) (Fin m) (QuadQuotient t ν p) =>
        liftMat X U ∈ gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next)).image
        (fun U => (X, U)))
    have hbij : (gramRepFinset (quadConj t ν (p ^ (k + 1))) S_next T_next).card = pairs.card := by
      refine Finset.card_bij
        (fun Y _ =>
          (Y.map π_k, Matrix.of (fun i j =>
            ⟨((zmodFiberEquiv p k).symm (Y i j).re).2,
              ((zmodFiberEquiv p k).symm (Y i j).im).2⟩))) ?_ ?_ ?_
      · intro Y hY
        rw [mem_gramRepFinset_iff] at hY
        have hX_mem : Y.map π_k ∈ gramRepFinset (quadConj t ν (p ^ k)) S_cur T_cur := by
          rw [mem_gramRepFinset_iff,
            ← sesquilinearGram_map_ringHom π_k (quadReduce_conj t ν hdvd_k), hY]
        have hrec : liftMat (Y.map π_k) (Matrix.of (fun i j =>
            ⟨((zmodFiberEquiv p k).symm (Y i j).re).2,
              ((zmodFiberEquiv p k).symm (Y i j).im).2⟩)) = Y := by
          apply Matrix.ext
          intro i j
          have hq1_eq : ∀ z : ZMod (p ^ (k + 1)),
              ZMod.castHom hdvd_k (ZMod (p ^ k)) z = ((zmodFiberEquiv p k).symm z).1 := by
            intro z
            set q := (zmodFiberEquiv p k).symm z
            have hzq : z = zmodFiberEquiv p k q := ((zmodFiberEquiv p k).apply_symm_apply z).symm
            rw [hzq, ← Prod.eta q]
            exact castHom_zmodFiberEquiv p k q.1 q.2
          apply QuadQuotient.ext
          · simp only [liftMat, Matrix.of_apply, qLift, Matrix.map_apply, π_k, quadReduce_def]
            rw [hq1_eq, Prod.eta, (zmodFiberEquiv p k).apply_symm_apply]
          · simp only [liftMat, Matrix.of_apply, qLift, Matrix.map_apply, π_k, quadReduce_def]
            rw [hq1_eq, Prod.eta, (zmodFiberEquiv p k).apply_symm_apply]
        rw [Finset.mem_biUnion]
        refine ⟨Y.map π_k, hX_mem, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrec, mem_gramRepFinset_iff]
        exact hY
      · intro Y₁ _ Y₂ _ h
        have hP := congrArg Prod.fst h
        have hQ := congrArg Prod.snd h
        have hq1_eq : ∀ z : ZMod (p ^ (k + 1)),
            ((zmodFiberEquiv p k).symm z).1 = ZMod.castHom hdvd_k (ZMod (p ^ k)) z := by
          intro z
          set q := (zmodFiberEquiv p k).symm z
          have hzq : z = zmodFiberEquiv p k q := ((zmodFiberEquiv p k).apply_symm_apply z).symm
          rw [hzq, ← Prod.eta q, castHom_zmodFiberEquiv]
        apply Matrix.ext
        intro i j
        apply QuadQuotient.ext
        · apply (zmodFiberEquiv p k).symm.injective
          ext
          · rw [hq1_eq, hq1_eq]
            exact congrArg QuadQuotient.re (congrFun (congrFun hP i) j)
          · exact congrArg QuadQuotient.re (congrFun (congrFun hQ i) j)
        · apply (zmodFiberEquiv p k).symm.injective
          ext
          · rw [hq1_eq, hq1_eq]
            exact congrArg QuadQuotient.im (congrFun (congrFun hP i) j)
          · exact congrArg QuadQuotient.im (congrFun (congrFun hQ i) j)
      · intro XU hXU
        rw [Finset.mem_biUnion] at hXU
        rcases hXU with ⟨X, _, himg⟩
        rw [Finset.mem_image] at himg
        rcases himg with ⟨U, hU, rfl⟩
        rw [Finset.mem_filter] at hU
        refine ⟨liftMat X U, hU.2, ?_⟩
        have hpX : (liftMat X U).map π_k = X := by
          apply Matrix.ext
          intro i j
          exact QuadQuotient.ext
            (castHom_zmodFiberEquiv p k (X i j).re (U i j).re)
            (castHom_zmodFiberEquiv p k (X i j).im (U i j).im)
        have hqU : Matrix.of (fun i j =>
            (⟨((zmodFiberEquiv p k).symm (liftMat X U i j).re).2,
              ((zmodFiberEquiv p k).symm (liftMat X U i j).im).2⟩ : QuadQuotient t ν p)) = U := by
          apply Matrix.ext
          intro i j
          apply QuadQuotient.ext
          · simp [liftMat, qLift]
          · simp [liftMat, qLift]
        exact Prod.ext hpX hqU
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun X _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro X₁ _ X₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [htotal, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Quadratic Density Tower Stabilization**: For odd prime `p ≠ 2`, `m ≤ n`, `k ≥ 1`, and
symmetric integral `S, T` with `ι_p(T mod p)` invertible in `M_m(QuadQuotient t ν p)`,
`quadLocalDensity t ν p n m k S T = quadLocalDensity t ν p n m 1 S T`. -/
theorem quadLocalDensity_eq_level_one {t ν : ℤ} {p n m k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hmn : m ≤ n)
    {S : Matrix (Fin n) (Fin n) ℤ} {T : Matrix (Fin m) (Fin m) ℤ}
    (hS_sym : S.transpose = S) (hT_sym : T.transpose = T)
    (hT_unit : IsUnit (T.map ((quadScalar t ν p).comp (Int.castRingHom (ZMod p))))) :
    quadLocalDensity t ν p n m k S T = quadLocalDensity t ν p n m 1 S T := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsym_herm : ∀ (N : ℕ) {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}, M.transpose = M →
      IsSigmaHermitian (quadConj t ν N)
        (M.map ((quadScalar t ν N).comp (Int.castRingHom (ZMod N)))) := by
    intro N d M hMsym
    rw [isSigmaHermitian_iff]
    apply Matrix.ext
    intro i j
    have hij : M j i = M i j := congrFun (congrFun hMsym i) j
    simp only [sesquilinearAdjoint_apply, Matrix.map_apply, RingHom.comp_apply,
      quadConj_quadScalar, hij]
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, quadLocalDensity_def t ν p n m (j + 1), quadLocalDensity_def t ν p n m j]
    let hdvd_j : p ^ j ∣ p ^ (j + 1) := pow_dvd_pow p (Nat.le_succ j)
    let hdvd_p : p ∣ p ^ (j + 1) := dvd_pow_self p (by omega)
    let φ_next := (quadScalar t ν (p ^ (j + 1))).comp (Int.castRingHom (ZMod (p ^ (j + 1))))
    let φ_cur := (quadScalar t ν (p ^ j)).comp (Int.castRingHom (ZMod (p ^ j)))
    let φ_p := (quadScalar t ν p).comp (Int.castRingHom (ZMod p))
    have hmapS : (S.map φ_next).map (quadReduce t ν hdvd_j) = S.map φ_cur := by
      apply Matrix.ext
      intro a b
      simp only [Matrix.map_apply]
      exact (map_intCast ((quadReduce t ν hdvd_j).comp φ_next) (S a b)).trans
        (map_intCast φ_cur (S a b)).symm
    have hmapT : (T.map φ_next).map (quadReduce t ν hdvd_j) = T.map φ_cur := by
      apply Matrix.ext
      intro a b
      simp only [Matrix.map_apply]
      exact (map_intCast ((quadReduce t ν hdvd_j).comp φ_next) (T a b)).trans
        (map_intCast φ_cur (T a b)).symm
    have hmapTp : (T.map φ_next).map (quadReduce t ν hdvd_p) = T.map φ_p := by
      apply Matrix.ext
      intro a b
      simp only [Matrix.map_apply]
      exact (map_intCast ((quadReduce t ν hdvd_p).comp φ_next) (T a b)).trans
        (map_intCast φ_p (T a b)).symm
    have hT_next_unit : IsUnit ((T.map φ_next).map (quadReduce t ν hdvd_p)) := by
      rwa [hmapTp]
    have hstep := quadGramRepCount_hensel_step hp2 hj hmn
      (hsym_herm (p ^ (j + 1)) hS_sym) (hsym_herm (p ^ (j + 1)) hT_sym) hT_next_unit
    dsimp only at hstep
    rw [hmapS, hmapT] at hstep
    rw [hstep, Nat.cast_mul, Nat.cast_pow]
    have hexp : (j + 1) * m * (2 * n - m) =
        m * (2 * n - m) + j * m * (2 * n - m) := by ring
    rw [hexp, pow_add, mul_div_mul_left _ _ (ne_of_gt (pow_pos hp_pos _))]

/-! ### 3. Sharpness: Persistent Ramified Obstruction Across Prime-Power Towers -/

/-- **Ramified Tower Obstruction Across All Levels**: For every `k ≥ 1`, in
`QuadQuotient 0 3 (3^k) = (ℤ/3^kℤ)[√-3]`, the unimodular target `T₂ = diag(2)` has zero
representation count and zero local density. -/
theorem ramified_tower_empty_all_levels {k : ℕ} [NeZero (3 ^ k)] (hk : 1 ≤ k) :
    let T₂ : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal (fun _ : Fin 1 => 2)
    gramRepCount (quadConj 0 3 (3 ^ k))
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 (3 ^ k)))
        (T₂.map ((quadScalar 0 3 (3 ^ k)).comp (Int.castRingHom (ZMod (3 ^ k))))) = 0 ∧
      quadLocalDensity 0 3 3 1 1 k 1 T₂ = 0 := by
  intro T₂
  let hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  let π := quadReduce 0 3 hdvd
  let φ_k := (quadScalar 0 3 (3 ^ k)).comp (Int.castRingHom (ZMod (3 ^ k)))
  have hcnt0 : gramRepCount (quadConj 0 3 (3 ^ k))
      (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 (3 ^ k))) (T₂.map φ_k) = 0 := by
    rw [gramRepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro X hX
    rw [mem_gramRepFinset_iff] at hX
    have hproj := congrArg (fun M => M.map π) hX
    rw [sesquilinearGram_map_ringHom π (quadReduce_conj 0 3 hdvd)] at hproj
    have h1_map : (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 (3 ^ k))).map π = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      simp
    have hT_map : (T₂.map φ_k).map π =
        Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 2) := by
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      simp only [T₂, Matrix.map_apply, Matrix.diagonal_apply_eq]
      exact (map_ofNat (π.comp φ_k) 2).trans (map_ofNat (quadScalar 0 3 3) 2).symm
    rw [h1_map, hT_map] at hproj
    have hmem3 : X.map π ∈ gramRepFinset (quadConj 0 3 3) 1
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 2)) :=
      (mem_gramRepFinset_iff _ _ _ _).mpr hproj
    have hempty3 : gramRepCount (quadConj 0 3 3)
        (1 : Matrix (Fin 1) (Fin 1) (QuadQuotient 0 3 3))
        (Matrix.diagonal (fun _ : Fin 1 => quadScalar 0 3 3 2)) = 0 :=
      ramified_mod3_norm_obstruction.2.2.1
    rw [gramRepCount_def, Finset.card_eq_zero] at hempty3
    rw [hempty3] at hmem3
    exact Finset.notMem_empty _ hmem3
  refine ⟨hcnt0, ?_⟩
  rw [quadLocalDensity_def]
  have h1_map : (1 : Matrix (Fin 1) (Fin 1) ℤ).map φ_k = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp
  rw [h1_map, hcnt0]
  simp

end UnitaryShimura.HenselHermitianDensity
