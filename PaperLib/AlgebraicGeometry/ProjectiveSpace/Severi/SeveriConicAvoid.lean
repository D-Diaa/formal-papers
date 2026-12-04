module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriRank

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tangential Conic Projections and Tangent Two-Plane Avoidance

Tangential conic projection analysis at generic rank-three points and generic avoidance of tangent
$2$-planes on closed Severi surfaces in $\mathbb{P}^5_K$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_conic_tangential_projection_of_rank_three`:
  at any point of second fundamental form rank $3$, every irreducible homogeneous tangential
  projection equation of degree $\ge 2$ has degree $2$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_poly_notMem_avoiding_two_plane`: generic
  tangent spaces avoid any fixed $2$-dimensional subspace $S \le \widehat{T}_{[v_0]} X$ containing
  $v_0$ at a rank-$3$ point.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := fun k ↦ by
  fin_cases k <;> assumption

private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ m : Fin 6, P m := fun m ↦ by
  fin_cases m <;> assumption

section ConicTangentialProjection

private lemma exists_rank_three_chart_at {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {v₀ : Fin 6 → K} (hv₀C : v₀ ∈ Projectivization.affineCone X) (hv₀ : v₀ ≠ 0)
    (hrk : ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
      e (Pi.single 0 1) = v₀ →
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' →
      ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f → sffQuadRank K f = 3) :
    ∃ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K))
      (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
      e (Pi.single 0 1) = v₀ ∧
      (∀ z : Fin 6 → K,
        e z ∈ Projectivization.affineTangentSpace X (Projectivization.mk K v₀ hv₀) ↔
          z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0) ∧
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' ∧ IsLocalImplicitFrame K X' f ∧
      quadJetW f 0 = MvPolynomial.X 0 ^ 2 ∧
      quadJetW f 1 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      quadJetW f 2 = MvPolynomial.X 1 ^ 2 := by
  obtain ⟨e₀, he₀_v₀, he₀_T, hX₀_cl, he₀_in, he₀_tan⟩ :=
    exists_coord_normalization_at_point hX hv₀C hv₀
  let X₀ := Projectivization.map e₀.symm.toLinearMap e₀.symm.injective '' X
  have hX₀ : IsNormalizedSeveriAtOrigin K X₀ := ⟨hX₀_cl, he₀_in, he₀_tan⟩
  obtain ⟨f₀, hf₀⟩ := exists_localImplicitFrame hX₀
  have hrk₀ : sffQuadRank K f₀ = 3 := hrk e₀ he₀_v₀ hX₀ f₀ hf₀
  obtain ⟨e_tn, f', he_tn0, he_tn_T, hX', hf', hq0, hq1, hq2⟩ :=
    exists_tangNormal_quadJetW_rank_three hX₀ hf₀ hrk₀
  let e := e_tn.trans e₀
  have he_v₀ : e (Pi.single 0 1) = v₀ := by
    change e₀ (e_tn (Pi.single 0 1)) = v₀
    rw [he_tn0, he₀_v₀]
  have he_T : ∀ z : Fin 6 → K,
      e z ∈ Projectivization.affineTangentSpace X (Projectivization.mk K v₀ hv₀) ↔
        z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z ↦
    (he₀_T (e_tn z)).trans (he_tn_T z).symm
  have hX_eq : Projectivization.map e.symm.toLinearMap e.symm.injective '' X =
      Projectivization.map e_tn.symm.toLinearMap e_tn.symm.injective '' X₀ := by
    ext p; simp only [Set.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Projectivization.map e₀.symm.toLinearMap e₀.symm.injective q, ⟨q, hq, rfl⟩, ?_⟩
      induction q using Projectivization.ind with | h u hu =>
      simp [Projectivization.map_mk, e]
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      induction q using Projectivization.ind with | h u hu =>
      simp [Projectivization.map_mk, e]
  exact ⟨e, f', he_v₀, he_T, hX_eq.symm ▸ hX', hX_eq.symm ▸ hf', hq0, hq1, hq2⟩

private lemma hasMinDeg_pow_two {K : Type*} [CommRing K] {P : MvPolynomial (Fin 2) K}
    (hP : HasMinDeg 2 P) : ∀ k : ℕ, HasMinDeg (2 * k) (P ^ k)
  | 0 => by rw [Nat.mul_zero, pow_zero]; exact fun _ _ ↦ Nat.zero_le _
  | k + 1 => by
    rw [Nat.mul_succ, pow_succ]
    exact hasMinDeg_mul (hasMinDeg_pow_two hP k) hP

private lemma hasMinDeg_pow_sub_pow_two {K : Type*} [CommRing K]
    {A B : MvPolynomial (Fin 2) K} (hA : HasMinDeg 2 A) (hB : HasMinDeg 2 B)
    (hAB : HasMinDeg 3 (A - B)) :
    ∀ k : ℕ, HasMinDeg (2 * k + 1) (A ^ k - B ^ k)
  | 0 => by rw [pow_zero, pow_zero, sub_self]; exact fun _ hs ↦ by simp at hs
  | k + 1 => by
    have hid : A ^ (k + 1) - B ^ (k + 1) =
        (A - B) * A ^ k + B * (A ^ k - B ^ k) := by ring
    rw [hid]
    have h1 : HasMinDeg (2 * (k + 1) + 1) ((A - B) * A ^ k) := by
      have hm := hasMinDeg_mul hAB (hasMinDeg_pow_two hA k)
      rwa [show 3 + 2 * k = 2 * (k + 1) + 1 by omega] at hm
    have h2 : HasMinDeg (2 * (k + 1) + 1) (B * (A ^ k - B ^ k)) := by
      have hm := hasMinDeg_mul hB (hasMinDeg_pow_sub_pow_two hA hB hAB k)
      rwa [show 2 + (2 * k + 1) = 2 * (k + 1) + 1 by omega] at hm
    exact hasMinDeg_add h1 h2

private lemma exists_div_conic {K : Type*} [CommRing K] (P : MvPolynomial (Fin 3) K) :
    let π₀₂ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2]
    ∃ H A B : MvPolynomial (Fin 3) K,
      π₀₂ A = A ∧ π₀₂ B = B ∧
      P = H * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2) +
        A * MvPolynomial.X 1 + B := by
  intro π₀₂
  induction P using MvPolynomial.induction_on with
  | C r =>
    exact ⟨0, 0, C r, map_zero _, aeval_C _ r, by ring⟩
  | add p q hp hq =>
    obtain ⟨Hp, Ap, Bp, hAp, hBp, rfl⟩ := hp
    obtain ⟨Hq, Aq, Bq, hAq, hBq, rfl⟩ := hq
    refine ⟨Hp + Hq, Ap + Aq, Bp + Bq, ?_, ?_, by ring⟩
    · rw [map_add, hAp, hAq]
    · rw [map_add, hBp, hBq]
  | mul_X p k hp =>
    obtain ⟨H, A, B, hA, hB, rfl⟩ := hp
    have hX0 : π₀₂ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [π₀₂]
    have hX2 : π₀₂ (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [π₀₂]
    revert k
    refine forall_fin3 ?_ ?_ ?_
    · exact ⟨H * MvPolynomial.X 0, A * MvPolynomial.X 0, B * MvPolynomial.X 0,
        by rw [map_mul, hA, hX0], by rw [map_mul, hB, hX0], by ring⟩
    · exact ⟨H * MvPolynomial.X 1 + A, B, A * MvPolynomial.X 0 * MvPolynomial.X 2,
        hB, by rw [map_mul, map_mul, hA, hX0, hX2], by ring⟩
    · exact ⟨H * MvPolynomial.X 2, A * MvPolynomial.X 2, B * MvPolynomial.X 2,
        by rw [map_mul, hA, hX2], by rw [map_mul, hB, hX2], by ring⟩

private lemma eq_zero_of_pi02_and_aeval_sq_zero {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin 3) K}
    (hπ : aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] P = P)
    (hev : aeval ![MvPolynomial.X (R := K) (0 : Fin 2) ^ 2, 0, MvPolynomial.X 1 ^ 2] P = 0) :
    P = 0 := by
  let ρ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
  let ι : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![MvPolynomial.X 0, MvPolynomial.X 2]
  let ψ_sq : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]
  have hιρ : ι.comp ρ = aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2] :=
    MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp [ι, ρ]
  have hψρ : ψ_sq.comp ρ = aeval ![MvPolynomial.X 0 ^ 2, 0, MvPolynomial.X 1 ^ 2] :=
    MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp [ψ_sq, ρ]
  have hP_eq : P = ι (ρ P) := by
    conv_lhs => rw [← hπ]
    exact (AlgHom.congr_fun hιρ P).symm
  have hψ0 : ψ_sq (ρ P) = 0 := (AlgHom.congr_fun hψρ P).trans hev
  have hψ_mon : ∀ (s : Fin 2 →₀ ℕ) (r : K), ψ_sq (monomial s r) = monomial (2 • s) r :=
    fun s r ↦ by
      rw [aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
      have hidx : Finsupp.single (0 : Fin 2) (2 * s 0) + Finsupp.single 1 (2 * s 1) = 2 • s := by
        ext i; fin_cases i <;> (simp [two_smul]; omega)
      rw [hidx]
  have hR0 : ρ P = 0 := by
    classical
    ext s
    have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
    rw [hz0]
    have hc : (ψ_sq (ρ P)).coeff (2 • s) = (ρ P).coeff s := by
      conv_lhs => rw [(ρ P).as_sum, map_sum]
      simp_rw [hψ_mon]
      rw [MvPolynomial.coeff_sum]
      by_cases hs : s ∈ (ρ P).support
      · rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; apply hts; ext i
          have hi := Finsupp.ext_iff.mp heq i
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
          omega
        · intro hnot; exact (hnot hs).elim
      · rw [Finset.sum_eq_zero]
        · exact (notMem_support_iff.mp hs).symm
        · intro t ht
          have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq; apply hts; ext i
          have hi := Finsupp.ext_iff.mp heq i
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
          omega
    have hz2 : (0 : MvPolynomial (Fin 2) K).coeff (2 • s) = 0 := by simp
    rw [← hc, hψ0, hz2]
  rw [hP_eq, hR0, map_zero]

private lemma conic_dvd_of_aeval_stdQ_eq_zero {K : Type*} [Field K] [CharZero K]
    {G : MvPolynomial (Fin 3) K}
    (hG : aeval ![MvPolynomial.X (R := K) (0 : Fin 2) ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2] G = 0) :
    (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2) ∣ G := by
  let stdQ : Fin 3 → MvPolynomial (Fin 2) K :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
  let sq02 : Fin 3 → MvPolynomial (Fin 2) K := ![MvPolynomial.X 0 ^ 2, 0, MvPolynomial.X 1 ^ 2]
  let π₀₂ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 2]
  obtain ⟨H, A, B, hA, hB, hdiv⟩ := exists_div_conic G
  have hcomp_sq : (aeval stdQ).comp π₀₂ = aeval sq02 :=
    MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp [stdQ, sq02, π₀₂]
  have hA_ev : aeval stdQ A = aeval sq02 A := by
    conv_lhs => rw [← hA]
    exact AlgHom.congr_fun hcomp_sq A
  have hB_ev : aeval stdQ B = aeval sq02 B := by
    conv_lhs => rw [← hB]
    exact AlgHom.congr_fun hcomp_sq B
  have hQ0_ev : aeval stdQ
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) K) = 0 := by
    simp [stdQ]; ring
  have hrel1 : aeval sq02 A * (MvPolynomial.X 0 * MvPolynomial.X 1) + aeval sq02 B = 0 := by
    have h := hG
    change aeval stdQ G = 0 at h
    rw [hdiv, map_add, map_add, map_mul, hQ0_ev, mul_zero, zero_add, map_mul, aeval_X,
      hA_ev, hB_ev] at h
    exact h
  let neg0 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![-MvPolynomial.X 0, MvPolynomial.X 1]
  have hneg_sq : neg0.comp (aeval sq02) = aeval sq02 :=
    MvPolynomial.algHom_ext fun k ↦ by fin_cases k <;> simp [neg0, sq02]
  have hnegA : neg0 (aeval sq02 A) = aeval sq02 A := AlgHom.congr_fun hneg_sq A
  have hnegB : neg0 (aeval sq02 B) = aeval sq02 B := AlgHom.congr_fun hneg_sq B
  have hrel2 : -(aeval sq02 A * (MvPolynomial.X 0 * MvPolynomial.X 1)) + aeval sq02 B = 0 := by
    have h := congrArg neg0 hrel1
    rw [map_add, map_mul, map_mul, hnegA, hnegB, map_zero] at h
    have hX01 : neg0 (MvPolynomial.X 0) * neg0 (MvPolynomial.X 1) =
        -(MvPolynomial.X 0 * MvPolynomial.X 1) := by simp [neg0]
    rw [hX01] at h
    linear_combination h
  have h2B : (2 : MvPolynomial (Fin 2) K) * aeval sq02 B = 0 := by
    linear_combination hrel1 + hrel2
  have h2ne : (2 : MvPolynomial (Fin 2) K) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (0 : Fin 2 → K)) h0
    rw [map_ofNat, map_zero] at hev
    exact two_ne_zero hev
  have hB_sq0 : aeval sq02 B = 0 := (mul_eq_zero.mp h2B).resolve_left h2ne
  have hX01_ne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0
    have hev11 := congrArg (eval ![1, 1]) h0
    simp at hev11
  have hA_sq0 : aeval sq02 A = 0 := by
    rw [hB_sq0, add_zero] at hrel1
    exact (mul_eq_zero.mp hrel1).resolve_right hX01_ne
  have hA0 : A = 0 := eq_zero_of_pi02_and_aeval_sq_zero hA hA_sq0
  have hB0 : B = 0 := eq_zero_of_pi02_and_aeval_sq_zero hB hB_sq0
  exact ⟨H, by rw [hdiv, hA0, hB0]; ring⟩

/-- **Conic Tangential Projection at Generic Rank-Three Points**: at any point $v_0 \in \widehat{X}
\setminus \{0\}$ of second fundamental form rank $3$, every irreducible homogeneous polynomial
$G \in K[W_0, W_1, W_2]$ of degree $d \ge 2$ whose pullback along a surjective linear projection
$\pi_p : K^6 \to K^3$ with $\ker \pi_p = \widehat{T}_{[v_0]} X$ belongs to $I(\widehat{X})$ has
degree $d = 2$. In particular, such a conic $Q_p$ exists. -/
theorem exists_conic_tangential_projection_of_rank_three {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {v₀ : Fin 6 → K} (hv₀C : v₀ ∈ Projectivization.affineCone X) (hv₀ : v₀ ≠ 0)
    (hrk : ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
      e (Pi.single 0 1) = v₀ →
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' →
      ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f → sffQuadRank K f = 3)
    {π_p : (Fin 6 → K) →ₗ[K] (Fin 3 → K)} (hsurj : Function.Surjective π_p)
    (hker : LinearMap.ker π_p =
      Projectivization.affineTangentSpace X (Projectivization.mk K v₀ hv₀)) :
    (∀ (d : ℕ) (G : MvPolynomial (Fin 3) K),
      2 ≤ d → G.IsHomogeneous d → Irreducible G →
      linearPullbackAlgHom π_p G ∈
        MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) → d = 2) ∧
    ∃ Q_p : MvPolynomial (Fin 3) K,
      Q_p.IsHomogeneous 2 ∧ Irreducible Q_p ∧
      linearPullbackAlgHom π_p Q_p ∈
        MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := by
  have hall_d2 : ∀ (d : ℕ) (G : MvPolynomial (Fin 3) K),
      2 ≤ d → G.IsHomogeneous d → Irreducible G →
      linearPullbackAlgHom π_p G ∈
        MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) → d = 2 := by
    intro d G hd2 hG_hom hG_irr hG_mem
    obtain ⟨e, f, -, he_T, hX', hf, hq0, hq1, hq2⟩ :=
      exists_rank_three_chart_at hX hv₀C hv₀ hrk
    let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
    let π' : (Fin 6 → K) →ₗ[K] (Fin 3 → K) := π_p.comp e.toLinearMap
    have hπ'_ker : ∀ z : Fin 6 → K, π' z = 0 ↔ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z ↦ by
      rw [← LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
        hker]
      exact he_T z
    let M_π : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun w ↦ π' ![0, 0, 0, w 0, w 1, w 2]
        map_add' := fun x y ↦ by
          have h : (![(0 : K), 0, 0, (x + y) 0, (x + y) 1, (x + y) 2] : Fin 6 → K) =
              ![0, 0, 0, x 0, x 1, x 2] + ![0, 0, 0, y 0, y 1, y 2] :=
            funext <| forall_fin6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          change π' _ = _; rw [h, map_add]
        map_smul' := fun r x ↦ by
          have h : (![(0 : K), 0, 0, (r • x) 0, (r • x) 1, (r • x) 2] : Fin 6 → K) =
              r • ![0, 0, 0, x 0, x 1, x 2] :=
            funext <| forall_fin6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          change π' _ = _; simp only [RingHom.id_apply, ← map_smul]; congr 1 }
    have hπ'_eq : ∀ z : Fin 6 → K, π' z = M_π ![z 3, z 4, z 5] := fun z ↦ by
      have hsub : π' (z - ![0, 0, 0, z 3, z 4, z 5]) = 0 :=
        (hπ'_ker _).mpr ⟨by simp, by simp, by simp⟩
      change π' z = π' ![0, 0, 0, z 3, z 4, z 5]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hsub)
    have hM_surj : Function.Surjective M_π := fun w ↦ by
      obtain ⟨y, rfl⟩ := hsurj w
      exact ⟨![(e.symm y) 3, (e.symm y) 4, (e.symm y) 5], by
        rw [← hπ'_eq (e.symm y)]; change π_p (e (e.symm y)) = _; rw [e.apply_symm_apply]⟩
    let e_π : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
      LinearEquiv.ofBijective M_π ⟨LinearMap.injective_iff_surjective.mpr hM_surj, hM_surj⟩
    let φ_π : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval fun a ↦ ∑ c : Fin 3, C (e_π (Pi.single c 1) a) * MvPolynomial.X c
    let ψ_π : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval fun a ↦ ∑ c : Fin 3, C (e_π.symm (Pi.single c 1) a) * MvPolynomial.X c
    have hψφ : ψ_π.comp φ_π = AlgHom.id K _ := MvPolynomial.algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ_π, ψ_π, aeval_X, map_sum, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq]
      have hlin : ∀ c' : Fin 3,
          (∑ c : Fin 3, e_π (Pi.single c 1) a * e_π.symm (Pi.single c' 1) c) =
            if c' = a then 1 else 0 := fun c' ↦ by
        have hexp : e_π.symm (Pi.single c' 1) =
            ∑ c : Fin 3, e_π.symm (Pi.single c' 1) c • Pi.single c (1 : K) := by
          ext c; simp [Pi.single_apply]
        have h := congrFun (congrArg e_π hexp) a
        rw [e_π.apply_symm_apply, map_sum, Finset.sum_apply] at h
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (e_π.symm _ _)] at h
        rw [← h, Pi.single_apply]
        by_cases hca : c' = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      trans ∑ c' : Fin 3, C (∑ c : Fin 3, e_π (Pi.single c 1) a * e_π.symm (Pi.single c' 1) c) *
          MvPolynomial.X c'
      · simp only [Fin.sum_univ_three, map_add, map_mul]; ring
      · simp_rw [hlin]; fin_cases a <;> simp
    have hφψ : φ_π.comp ψ_π = AlgHom.id K _ := MvPolynomial.algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ_π, ψ_π, aeval_X, map_sum, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq]
      have hlin : ∀ c' : Fin 3,
          (∑ c : Fin 3, e_π.symm (Pi.single c 1) a * e_π (Pi.single c' 1) c) =
            if c' = a then 1 else 0 := fun c' ↦ by
        have hexp : e_π (Pi.single c' 1) =
            ∑ c : Fin 3, e_π (Pi.single c' 1) c • Pi.single c (1 : K) := by
          ext c; simp [Pi.single_apply]
        have h := congrFun (congrArg e_π.symm hexp) a
        rw [e_π.symm_apply_apply, map_sum, Finset.sum_apply] at h
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (e_π _ _)] at h
        rw [← h, Pi.single_apply]
        by_cases hca : c' = a
        · subst hca; simp
        · simp [hca, Ne.symm hca]
      trans ∑ c' : Fin 3, C (∑ c : Fin 3, e_π.symm (Pi.single c 1) a * e_π (Pi.single c' 1) c) *
          MvPolynomial.X c'
      · simp only [Fin.sum_univ_three, map_add, map_mul]; ring
      · simp_rw [hlin]; fin_cases a <;> simp
    let G' := φ_π G
    have hG'_irr : Irreducible G' := by
      refine ⟨fun hu ↦ hG_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
        refine isUnit_iff_exists_inv.mpr ⟨ψ_π u, ?_⟩
        have h := congrArg ψ_π hu_eq
        rw [map_mul, map_one, show ψ_π G' = (ψ_π.comp φ_π) G from rfl, hψφ, AlgHom.id_apply] at h
        exact h
      · have h := congrArg ψ_π hab
        rw [map_mul, show ψ_π G' = (ψ_π.comp φ_π) G from rfl, hψφ, AlgHom.id_apply] at h
        rcases hG_irr.isUnit_or_isUnit h with hua | hub
        · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hua
          left; refine isUnit_iff_exists_inv.mpr ⟨φ_π u, ?_⟩
          have h2 := congrArg φ_π hu_eq
          rw [map_mul, map_one, show φ_π (ψ_π a) = (φ_π.comp ψ_π) a from rfl, hφψ,
            AlgHom.id_apply] at h2
          exact h2
        · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hub
          right; refine isUnit_iff_exists_inv.mpr ⟨φ_π u, ?_⟩
          have h2 := congrArg φ_π hu_eq
          rw [map_mul, map_one, show φ_π (ψ_π b) = (φ_π.comp ψ_π) b from rfl, hφψ,
            AlgHom.id_apply] at h2
          exact h2
    have hG'_hom : G'.IsHomogeneous d := by
      classical
      have hlin : ∀ a : Fin 3,
          (∑ c : Fin 3, C (e_π (Pi.single c 1) a) * MvPolynomial.X c).IsHomogeneous 1 := fun a ↦
        Submodule.sum_mem (homogeneousSubmodule (Fin 3) K 1) fun c _ ↦ (isHomogeneous_X K c).C_mul _
      change φ_π G ∈ homogeneousSubmodule (Fin 3) K d
      rw [G.as_sum, map_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hstep : ∀ S : Finset (Fin 3),
          (∏ a ∈ S, (∑ c : Fin 3, C (e_π (Pi.single c 1) a) * MvPolynomial.X c) ^ s a).IsHomogeneous
            (∑ a ∈ S, s a) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simpa using isHomogeneous_one (Fin 3) K
        | insert a T haT ih =>
          rw [Finset.prod_insert haT, Finset.sum_insert haT]
          have ha := (hlin a).pow (s a); rw [one_mul] at ha
          exact ha.mul ih
      have hds : ∑ a : Fin 3, s a = d := by
        have hd := hG_hom (mem_support_iff.mp hs)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
        simpa using hd
      have hprod := hstep Finset.univ
      rw [hds] at hprod
      exact hprod.C_mul _
    have hev_φ_π : ∀ (w : Fin 3 → K) (P : MvPolynomial (Fin 3) K),
        eval w (φ_π P) = eval (e_π w) P := fun w P ↦ by
      have hw_eq : ∀ a : Fin 3, (∑ c : Fin 3, e_π (Pi.single c 1) a * w c) = e_π w a := fun a ↦ by
        conv_rhs => rw [show w = ∑ c : Fin 3, w c • Pi.single c (1 : K) by
          ext c; simp [Pi.single_apply]]
        simp [mul_comm]
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p a hp =>
        rw [map_mul, eval_mul, hp]; dsimp only [φ_π]; rw [aeval_X]; simp [hw_eq a]
    have hG'_aff : aeval (fun c : Fin 3 ↦ MvPolynomial.X (Sum.inr c)) G' ∈ affIdeal K X' :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
        have hc := AlgHom.congr_fun
          (comp_aeval (fun c : Fin 3 ↦ MvPolynomial.X (Sum.inr c)) (aeval uw)) G'
        simp only [AlgHom.comp_apply, aeval_eq_eval, eval_X] at hc
        rw [aeval_eq_eval, hc, hev_φ_π]
        have hew : e_π (fun c ↦ uw (Sum.inr c)) = π_p (e (affLift uw)) := by
          change M_π (fun c ↦ uw (Sum.inr c)) = π' (affLift uw)
          rw [hπ'_eq (affLift uw)]
          congr 1; ext c; fin_cases c
          · exact (affLift_liftIdx uw (Sum.inr 0)).symm
          · exact (affLift_liftIdx uw (Sum.inr 1)).symm
          · exact (affLift_liftIdx uw (Sum.inr 2)).symm
        rw [hew, ← eval_linearPullbackAlgHom]
        have he_cone : e (affLift uw) ∈ Projectivization.affineCone X := by
          have hc' : affLift uw ∈ Projectivization.affineCone X' := huw
          rw [Projectivization.affineCone_image_map_linearEquiv] at hc'
          obtain ⟨v, hvC, hv_eq⟩ := hc'
          have : e (affLift uw) = v := by rw [← hv_eq, e.apply_symm_apply]
          exact this ▸ hvC
        simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hG_mem _ he_cone
    have hjet_van : HasMinDeg (2 * d + 2) (aeval (jetW f (2 * d)) G') := by
      have h := (mem_affIdeal_iff_forall_jetW hX' hf _).mp hG'_aff (2 * d)
      have hcomp :
          (aeval (Sum.elim MvPolynomial.X (jetW f (2 * d))) :
              MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K).comp
            (aeval (fun c : Fin 3 ↦ MvPolynomial.X (Sum.inr c)) :
              MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2 ⊕ Fin 3) K) =
            aeval (jetW f (2 * d)) :=
        MvPolynomial.algHom_ext fun c ↦ by simp
      rwa [← AlgHom.comp_apply, hcomp] at h
    let stdQ : Fin 3 → MvPolynomial (Fin 2) K :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
    have hstdQ_eq : quadJetW f = stdQ := funext (forall_fin3 hq0 hq1 hq2)
    have hstdQ_min2 : ∀ c : Fin 3, HasMinDeg 2 (stdQ c) := fun c ↦ by
      rw [← hstdQ_eq]
      rw [hasMinDeg_iff_homogeneousComponent]
      intro k hk; ext s
      have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
      rw [MvPolynomial.coeff_homogeneousComponent, hz0]
      split_ifs with hs
      · by_contra hc0
        have h2 := isHomogeneous_two_quadJetW f c hc0
        change (s.sum fun _ m ↦ m) = k at hs
        rw [Finsupp.weight_apply,
          show (s.sum fun l m ↦ m • (1 : Fin 2 → ℕ) l) = s.sum fun _ m ↦ m by simp] at h2
        omega
      · rfl
    have hjet_sub_min3 : ∀ c : Fin 3, HasMinDeg 3 (jetW f (2 * d) c - stdQ c) := fun c ↦ by
      rw [← hstdQ_eq, ← homogeneousComponent_two_jetW hf (by omega : 1 ≤ 2 * d) c,
        hasMinDeg_iff_homogeneousComponent]
      intro k hk; rw [map_sub]
      by_cases hk2 : k = 2
      · subst hk2; ext s
        simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> simp
      · rw [(hasMinDeg_iff_homogeneousComponent 2 _).mp (hasMinDeg_jetW_two hf (2 * d) c) k
          (by omega), zero_sub, neg_eq_zero]
        ext s
        have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
        rw [MvPolynomial.coeff_homogeneousComponent, hz0]
        split_ifs with hs
        · by_contra hc0
          have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 (jetW f (2 * d) c) hc0
          change (s.sum fun _ m ↦ m) = k at hs
          rw [Finsupp.weight_apply,
            show (s.sum fun l m ↦ m • (1 : Fin 2 → ℕ) l) = s.sum fun _ m ↦ m by simp] at h2
          omega
        · rfl
    have hdiff_min : HasMinDeg (2 * d + 1) (aeval (jetW f (2 * d)) G' - aeval stdQ G') := by
      classical
      rw [G'.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine hasMinDeg_sum G'.support _ fun s hs ↦ ?_
      rw [aeval_monomial, aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← mul_sub]
      have hds : ∑ c : Fin 3, s c = d := by
        have hd := hG'_hom (mem_support_iff.mp hs)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
        simpa using hd
      have hstep : ∀ S : Finset (Fin 3),
          HasMinDeg (2 * (∑ c ∈ S, s c) + 1)
            (∏ c ∈ S, jetW f (2 * d) c ^ s c - ∏ c ∈ S, stdQ c ^ s c) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.prod_empty, sub_self]
          exact fun _ h ↦ by simp at h
        | insert c T hcT ih =>
          rw [Finset.prod_insert hcT, Finset.prod_insert hcT, Finset.sum_insert hcT]
          have hid : jetW f (2 * d) c ^ s c * (∏ b ∈ T, jetW f (2 * d) b ^ s b) -
              stdQ c ^ s c * (∏ b ∈ T, stdQ b ^ s b) =
              (jetW f (2 * d) c ^ s c - stdQ c ^ s c) * (∏ b ∈ T, jetW f (2 * d) b ^ s b) +
              stdQ c ^ s c * (∏ b ∈ T, jetW f (2 * d) b ^ s b - ∏ b ∈ T, stdQ b ^ s b) := by ring
          rw [hid]
          have hp_jet : ∀ U : Finset (Fin 3),
              HasMinDeg (2 * ∑ b ∈ U, s b) (∏ b ∈ U, jetW f (2 * d) b ^ s b) := fun U ↦ by
            induction U using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Nat.mul_zero, Finset.prod_empty]
              exact fun _ _ ↦ Nat.zero_le _
            | insert b V hbV ihV =>
              rw [Finset.prod_insert hbV, Finset.sum_insert hbV, Nat.mul_add]
              exact hasMinDeg_mul
                (hasMinDeg_pow_two (hasMinDeg_jetW_two hf (2 * d) b) (s b)) ihV
          have h1 := hasMinDeg_mul
            (hasMinDeg_pow_sub_pow_two (hasMinDeg_jetW_two hf (2 * d) c) (hstdQ_min2 c)
              (hjet_sub_min3 c) (s c)) (hp_jet T)
          rw [show (2 * s c + 1) + 2 * ∑ b ∈ T, s b = 2 * (s c + ∑ b ∈ T, s b) + 1 by omega] at h1
          have h2 := hasMinDeg_mul (hasMinDeg_pow_two (hstdQ_min2 c) (s c)) ih
          rw [show 2 * s c + (2 * ∑ b ∈ T, s b + 1) = 2 * (s c + ∑ b ∈ T, s b) + 1 by omega] at h2
          exact hasMinDeg_add h1 h2
      have htot := hstep Finset.univ
      rw [hds] at htot
      have hmul := hasMinDeg_mul (fun _ _ ↦ Nat.zero_le _ : HasMinDeg 0 (C (G'.coeff s))) htot
      rwa [zero_add] at hmul
    have hstdQ_min : HasMinDeg (2 * d + 1) (aeval stdQ G') := by
      have h1 := hasMinDeg_mono (by omega : 2 * d + 1 ≤ 2 * d + 2) hjet_van
      have hsub := hasMinDeg_sub h1 hdiff_min
      rwa [sub_sub_cancel] at hsub
    have hstdQ_hom : (aeval stdQ G').IsHomogeneous (2 * d) := by
      classical
      change aeval stdQ G' ∈ homogeneousSubmodule (Fin 2) K (2 * d)
      rw [G'.as_sum, map_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hstep : ∀ S : Finset (Fin 3),
          (∏ c ∈ S, stdQ c ^ s c).IsHomogeneous (2 * ∑ c ∈ S, s c) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simpa using isHomogeneous_one (Fin 2) K
        | insert c T hcT ih =>
          rw [Finset.prod_insert hcT, Finset.sum_insert hcT, Nat.mul_add]
          have hc_hom : (stdQ c).IsHomogeneous 2 := hstdQ_eq ▸ isHomogeneous_two_quadJetW f c
          exact (hc_hom.pow (s c)).mul ih
      have hds : ∑ c : Fin 3, s c = d := by
        have hd := hG'_hom (mem_support_iff.mp hs)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
        simpa using hd
      have hprod := hstep Finset.univ
      rw [hds] at hprod
      exact hprod.C_mul _
    have hstdQ_zero : aeval stdQ G' = 0 := by
      have hc := (hasMinDeg_iff_homogeneousComponent (2 * d + 1) _).mp hstdQ_min (2 * d) (by omega)
      rwa [MvPolynomial.homogeneousComponent_of_mem hstdQ_hom, ite_eq_left rfl] at hc
    obtain ⟨H, hG'_fac⟩ := conic_dvd_of_aeval_stdQ_eq_zero hstdQ_zero
    let Q₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2
    have hQ₀_not_unit : ¬ IsUnit Q₀ := by
      rintro ⟨u, hu_eq⟩
      have h := congrArg (eval (0 : Fin 3 → K)) u.val_inv
      rw [hu_eq, eval_mul, map_one] at h
      have h0 : eval (0 : Fin 3 → K) Q₀ = 0 := by simp [Q₀]
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    have hH_unit : IsUnit H :=
      (hG'_irr.isUnit_or_isUnit hG'_fac).resolve_left hQ₀_not_unit
    obtain ⟨U, hHU⟩ := isUnit_iff_exists_inv.mp hH_unit
    let γ : Fin 3 → Polynomial K := ![0, Polynomial.X, 0]
    have hγH_mul : aeval γ H * aeval γ U = 1 := by rw [← map_mul, hHU, map_one]
    have hγH0 : aeval γ H ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [h0, zero_mul] at hγH_mul; exact hγH_mul)
    have hγU0 : aeval γ U ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [h0, mul_zero] at hγH_mul; exact hγH_mul)
    have hdeg0 : (aeval γ H).natDegree = 0 := by
      have hd := Polynomial.natDegree_mul hγH0 hγU0
      rw [hγH_mul, Polynomial.natDegree_one] at hd
      omega
    have hγH_eq : aeval γ H = Polynomial.C ((aeval γ H).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    let r₀ := (aeval γ H).coeff 0
    have hr₀_ne : r₀ ≠ 0 := fun hr0 ↦ hγH0 (by
      rw [hγH_eq]; change Polynomial.C r₀ = 0; rw [hr0, map_zero])
    have hγG'_lhs : aeval γ G' = Polynomial.C r₀ * Polynomial.X ^ 2 := by
      rw [hG'_fac, map_mul, hγH_eq]
      have hγQ₀ : aeval γ Q₀ = Polynomial.X ^ 2 := by simp [Q₀, γ]
      rw [hγQ₀, mul_comm]
    have hγG'_rhs : aeval γ G' = Polynomial.C (eval ![0, 1, 0] G') * Polynomial.X ^ d := by
      have hdiff0 : aeval γ G' - Polynomial.C (eval ![0, 1, 0] G') * Polynomial.X ^ d = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ <|
          Set.infinite_univ.mono fun t _ ↦ by
            rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            have hc := AlgHom.congr_fun (comp_aeval γ (Polynomial.aeval t)) G'
            simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc
            have hvec : (fun k : Fin 3 ↦ Polynomial.eval t (γ k)) =
                t • (![0, 1, 0] : Fin 3 → K) := by
              ext k; fin_cases k <;> simp [γ]
            rw [hc, hvec, hG'_hom.eval_smul]; ring
      exact sub_eq_zero.mp hdiff0
    have heq_poly := hγG'_lhs.symm.trans hγG'_rhs
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) heq_poly
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow] at hc2
    by_contra hne2
    rw [ite_eq_right (Ne.symm hne2)] at hc2
    exact hr₀_ne hc2
  refine ⟨hall_d2, ?_⟩
  obtain ⟨d, Q_p, hd2, hQ_hom, hQ_irr, hQ_mem⟩ :=
    exists_tangential_projection_poly hX
      ((Projectivization.mem_affineCone_iff_mk_mem hv₀).mp hv₀C) hsurj hker
  have hd_eq : d = 2 := hall_d2 d Q_p hd2 hQ_hom hQ_irr hQ_mem
  exact ⟨Q_p, hd_eq ▸ hQ_hom, hQ_irr, hQ_mem⟩

end ConicTangentialProjection

section AvoidTwoPlane

private lemma exists_linear_rel_coord12_of_finrank_two {K : Type*} [Field K]
    {S' : Submodule K (Fin 6 → K)} (hS'_dim : Module.finrank K S' = 2)
    (he0_S' : Pi.single 0 (1 : K) ∈ S') :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ z ∈ S', α * z 1 + β * z 2 = 0 := by
  let proj12 : ↥S' →ₗ[K] (Fin 2 → K) :=
    { toFun := fun z ↦ ![z.1 1, z.1 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  have hker_pos : 1 ≤ Module.finrank K ↥(LinearMap.ker proj12) := by
    by_contra hlt
    have h0 : Module.finrank K ↥(LinearMap.ker proj12) = 0 := by omega
    have hbot : LinearMap.ker proj12 = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hm : (⟨Pi.single 0 1, he0_S'⟩ : ↥S') ∈ LinearMap.ker proj12 := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [proj12]
    rw [hbot, Submodule.mem_bot] at hm
    have hc := congrFun (congrArg Subtype.val hm) 0
    simp at hc
  have hrng_le1 : Module.finrank K ↥(LinearMap.range proj12) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj12
    rw [hS'_dim] at hrn
    omega
  by_cases hbot : LinearMap.range proj12 = ⊥
  · refine ⟨1, 0, Or.inl one_ne_zero, fun z hz ↦ ?_⟩
    have hm : proj12 ⟨z, hz⟩ ∈ (⊥ : Submodule K (Fin 2 → K)) :=
      hbot ▸ LinearMap.mem_range_self proj12 ⟨z, hz⟩
    rw [Submodule.mem_bot] at hm
    have hz1 : z 1 = 0 := congrFun hm 0
    simp [hz1]
  · obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hw_or : w 1 ≠ 0 ∨ -w 0 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hw_ne; ext i; fin_cases i
      · exact neg_eq_zero.mp h0.2
      · exact h0.1
    have hle_w : (K ∙ w) ≤ LinearMap.range proj12 :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)
    have hdim_w : Module.finrank K ↥(K ∙ w) = 1 := finrank_span_singleton hw_ne
    have hdim_rng : Module.finrank K ↥(LinearMap.range proj12) = 1 :=
      le_antisymm hrng_le1 (hdim_w ▸ Submodule.finrank_mono hle_w)
    have hspan_eq : (K ∙ w) = LinearMap.range proj12 :=
      Submodule.eq_of_le_of_finrank_eq hle_w (hdim_w.trans hdim_rng.symm)
    refine ⟨w 1, -w 0, hw_or, fun z hz ↦ ?_⟩
    have hm : proj12 ⟨z, hz⟩ ∈ K ∙ w := hspan_eq.symm ▸ LinearMap.mem_range_self proj12 ⟨z, hz⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hz1 : z 1 = c * w 0 := (congrFun hc 0).symm
    have hz2 : z 2 = c * w 1 := (congrFun hc 1).symm
    rw [hz1, hz2]; ring

private lemma det_avoid_matrix_notMem_affIdeal {K : Type*} [Field K] [CharZero K]
    {X' : Set (ℙ K (Fin 6 → K))} (hX' : IsNormalizedSeveriAtOrigin K X')
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X' f)
    (hq0 : quadJetW f 0 = MvPolynomial.X 0 ^ 2)
    (hq2 : quadJetW f 2 = MvPolynomial.X 1 ^ 2)
    {α β : K} (hαβ_ne : α ≠ 0 ∨ β ≠ 0) :
    Matrix.det
      ![![C α * MvPolynomial.X (Sum.inl 0) + C β * MvPolynomial.X (Sum.inl 1), C α, C β],
        ![(jacW f).det * MvPolynomial.X (Sum.inr 0),
          cramerVec f 0 (Sum.inr 0), cramerVec f 1 (Sum.inr 0)],
        ![(jacW f).det * MvPolynomial.X (Sum.inr 2),
          cramerVec f 0 (Sum.inr 2), cramerVec f 1 (Sum.inr 2)]] ∉ affIdeal K X' := by
  let M_S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
    ![![C α * MvPolynomial.X (Sum.inl 0) + C β * MvPolynomial.X (Sum.inl 1), C α, C β],
      ![(jacW f).det * MvPolynomial.X (Sum.inr 0),
        cramerVec f 0 (Sum.inr 0), cramerVec f 1 (Sum.inr 0)],
      ![(jacW f).det * MvPolynomial.X (Sum.inr 2),
        cramerVec f 0 (Sum.inr 2), cramerVec f 1 (Sum.inr 2)]]
  change M_S.det ∉ affIdeal K X'
  intro hmem
  have hjet4 := hasMinDeg_mono (by decide : 4 ≤ 4 + 2)
    ((mem_affIdeal_iff_forall_jetW hX' hf _).mp hmem 4)
  have hslope : ∀ m : K, 2 * m * (α + β * m) = 0 := fun m ↦ by
    let ψ_m : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      aeval ![Polynomial.X, Polynomial.C m * Polynomial.X]
    let φ4 : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval (Sum.elim MvPolynomial.X (jetW f 4))
    have hψ_minDeg : ∀ {d : ℕ} {P : MvPolynomial (Fin 2) K},
        HasMinDeg d P → Polynomial.X ^ d ∣ ψ_m P := by
      intro d P hP
      classical
      rw [P.as_sum, map_sum]
      refine Finset.dvd_sum fun s hs ↦ ?_
      have hdeg : d ≤ ∑ i : Fin 2, s i := by
        have h := hP s hs
        rwa [Finsupp.sum_fintype _ _ (by simp)] at h
      rw [aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      have hpow : Polynomial.X ^ (∑ i : Fin 2, s i) ∣
          Polynomial.C (P.coeff s) *
            (Polynomial.X ^ s 0 * (Polynomial.C m ^ s 1 * Polynomial.X ^ s 1)) := by
        rw [Fin.sum_univ_two, pow_add]
        exact ⟨Polynomial.C (P.coeff s) * Polynomial.C m ^ s 1, by ring⟩
      exact (pow_dvd_pow Polynomial.X hdeg).trans hpow
    have hdvd4 : Polynomial.X ^ 4 ∣ ψ_m (φ4 M_S.det) := hψ_minDeg hjet4
    have h0_eval : ∀ P : MvPolynomial (Fin 2 ⊕ Fin 3) K,
        Polynomial.eval 0 (ψ_m (φ4 P)) = eval 0 P := fun P ↦ by
      have hc1 := AlgHom.congr_fun
        (comp_aeval (Sum.elim MvPolynomial.X (jetW f 4))
          (Polynomial.aeval (0 : K) |>.comp ψ_m)) P
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc1
      have hz : (fun k : Fin 2 ⊕ Fin 3 ↦ Polynomial.eval 0 (ψ_m (Sum.elim MvPolynomial.X
          (jetW f 4) k))) = 0 := by
        ext (i | c)
        · fin_cases i <;> simp [ψ_m]
        · change Polynomial.eval 0 (ψ_m (jetW f 4 c)) = 0
          have hd2 := hψ_minDeg (hasMinDeg_jetW_two hf 4 c)
          obtain ⟨r, hr⟩ := hd2
          rw [hr]; simp
      rw [hc1, hz]
    have hderiv_eval : ∀ c : Fin 3, ∀ i : Fin 2,
        (ψ_m (φ4 (cramerVec f i (Sum.inr c)))).coeff 1 =
          eval 0 (pderiv (Sum.inl 0) (cramerVec f i (Sum.inr c))) +
            m * eval 0 (pderiv (Sum.inl 1) (cramerVec f i (Sum.inr c))) := fun c i ↦ by
      generalize hG_def : cramerVec f i (Sum.inr c) = G
      let L : MvPolynomial (Fin 2 ⊕ Fin 3) K :=
        C (eval 0 (pderiv (Sum.inl 0) G)) * MvPolynomial.X (Sum.inl 0) +
        C (eval 0 (pderiv (Sum.inl 1) G)) * MvPolynomial.X (Sum.inl 1) +
        ∑ d : Fin 3, C (eval 0 (pderiv (Sum.inr d) G)) * MvPolynomial.X (Sum.inr d)
      have hGL_0 : eval 0 (G - L) = 0 := by
        rw [map_sub, ← hG_def, eval_zero_cramerVec_inr hf]
        simp [L]
      have hGL_p : ∀ k : Fin 2 ⊕ Fin 3, eval 0 (pderiv k (G - L)) = 0 := by
        rintro (j | d)
        · rw [map_sub]; fin_cases j <;> simp [L]
        · rw [map_sub]; simp [L, pderiv_X, Pi.single_apply]
      have hGL_min2 : HasMinDeg 2 (G - L) :=
        hasMinDeg_succ_of_pderiv hGL_0 fun k ↦ (hasMinDeg_one_iff_eval_zero _).mpr (hGL_p k)
      have hφ_min2 : HasMinDeg 2 (φ4 (G - L)) :=
        hasMinDeg_aeval (fun k ↦ by
          rcases k with j | d
          · exact (hasMinDeg_one_iff_eval_zero _).mpr (by simp)
          · exact hasMinDeg_mono (by decide : 1 ≤ 2) (hasMinDeg_jetW_two hf 4 d)) hGL_min2
      have hdvd_GL : Polynomial.X ^ 2 ∣ ψ_m (φ4 (G - L)) := hψ_minDeg hφ_min2
      have hc_sub : (ψ_m (φ4 (G - L))).coeff 1 = 0 :=
        (Polynomial.X_pow_dvd_iff.mp hdvd_GL) 1 (by decide)
      rw [map_sub, map_sub, Polynomial.coeff_sub, sub_eq_zero] at hc_sub
      rw [hc_sub]
      have hdvd_inr : ∀ d : Fin 3, Polynomial.X ^ 2 ∣ ψ_m (jetW f 4 d) := fun d ↦
        hψ_minDeg (hasMinDeg_jetW_two hf 4 d)
      have hsum_c1 : (∑ d : Fin 3,
          Polynomial.C (eval 0 (pderiv (Sum.inr d) G)) * ψ_m (jetW f 4 d)).coeff 1 = 0 :=
        (Polynomial.X_pow_dvd_iff.mp
          (Finset.dvd_sum fun d _ ↦ dvd_mul_of_dvd_right (hdvd_inr d) _)) 1 (by decide)
      have hφL : ψ_m (φ4 L) =
          Polynomial.C (eval 0 (pderiv (Sum.inl 0) G)) * Polynomial.X +
          Polynomial.C (eval 0 (pderiv (Sum.inl 1) G)) * (Polynomial.C m * Polynomial.X) +
          ∑ d : Fin 3, Polynomial.C (eval 0 (pderiv (Sum.inr d) G)) * ψ_m (jetW f 4 d) := by
        simp [L, φ4, ψ_m]
      rw [hφL, Polynomial.coeff_add, hsum_c1, add_zero]
      simp [mul_comm m]
    have hf2_val : ∀ (c : Fin 3) (j i : Fin 2),
        -eval 0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c))) =
          eval 0 (pderiv j (pderiv i (quadJetW f c))) := fun c j i ↦ by
      let g0 := aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K)) (f c)
      have hp_g0 : eval 0 (pderiv j (pderiv i g0)) =
          eval 0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c))) := by
        dsimp only [g0]
        rw [pderiv_aeval_sum_elim]
        simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [pderiv_aeval_sum_elim]
        simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
        have hc0 := AlgHom.congr_fun
          (comp_aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K))
            (aeval (0 : Fin 2 → K)))
          (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c)))
        simp only [AlgHom.comp_apply, aeval_eq_eval] at hc0
        have hz0 : (fun k : Fin 2 ⊕ Fin 3 ↦
            eval (0 : Fin 2 → K) (Sum.elim MvPolynomial.X 0 k)) = 0 := by
          ext (_ | _) <;> simp
        rwa [hz0] at hc0
      rw [← hp_g0]
      have hrem3 : HasMinDeg 3 (g0 - MvPolynomial.homogeneousComponent 2 g0) := by
        have hg0_min : HasMinDeg 2 g0 := by
          have h := hasMinDeg_neg (hasMinDeg_jetW_two hf 1 c)
          rw [jetW_succ, jetW_zero, show (0 : Fin 3 → MvPolynomial (Fin 2) K) c = 0 from rfl,
            zero_sub, neg_neg] at h
          exact h
        rw [hasMinDeg_iff_homogeneousComponent]
        intro k hk; rw [map_sub]
        by_cases hk2 : k = 2
        · subst hk2; ext s; simp only [MvPolynomial.coeff_sub,
            MvPolynomial.coeff_homogeneousComponent]; split_ifs <;> simp
        · rw [(hasMinDeg_iff_homogeneousComponent 2 g0).mp hg0_min k (by omega), zero_sub,
            neg_eq_zero]
          ext s; have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
          rw [MvPolynomial.coeff_homogeneousComponent, hz0]
          split_ifs with hs
          · by_contra hc0
            have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 g0 hc0
            change (s.sum fun _ r ↦ r) = k at hs
            rw [Finsupp.weight_apply,
              show (s.sum fun l r ↦ r • (1 : Fin 2 → ℕ) l) = s.sum fun _ r ↦ r by simp] at h2
            omega
          · rfl
      have hp_rem0 : eval 0 (pderiv j (pderiv i (g0 - MvPolynomial.homogeneousComponent 2 g0))) =
          0 :=
        (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv j (hasMinDeg_pderiv i hrem3))
      rw [map_sub, map_sub, map_sub, sub_eq_zero] at hp_rem0
      change -eval 0 (pderiv j (pderiv i g0)) =
        eval 0 (pderiv j (pderiv i (-MvPolynomial.homogeneousComponent 2 g0)))
      rw [map_neg, map_neg, map_neg, hp_rem0]
    have hcram_dvd1 : ∀ (c : Fin 3) (i : Fin 2),
        ∃ q : Polynomial K, ψ_m (φ4 (cramerVec f i (Sum.inr c))) = Polynomial.X * q ∧
          Polynomial.eval 0 q =
            eval 0 (pderiv 0 (pderiv i (quadJetW f c))) +
              m * eval 0 (pderiv 1 (pderiv i (quadJetW f c))) := fun c i ↦ by
      have h0 : Polynomial.eval 0 (ψ_m (φ4 (cramerVec f i (Sum.inr c)))) = 0 := by
        rw [h0_eval, eval_zero_cramerVec_inr hf]
      obtain ⟨q, hq⟩ : Polynomial.X ∣ ψ_m (φ4 (cramerVec f i (Sum.inr c))) := by
        rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]
        exact h0
      refine ⟨q, hq, ?_⟩
      have hc1 := hderiv_eval c i
      rw [hq, mul_comm Polynomial.X q, Polynomial.coeff_mul_X,
        Polynomial.coeff_zero_eq_eval_zero, eval_zero_pderiv_inl_cramerVec_inr hf 0 i c,
        eval_zero_pderiv_inl_cramerVec_inr hf 1 i c, hf2_val c 0 i, hf2_val c 1 i] at hc1
      exact hc1
    obtain ⟨q₁₁, hq₁₁, hq₁₁_0⟩ := hcram_dvd1 0 0
    obtain ⟨q₁₂, hq₁₂, hq₁₂_0⟩ := hcram_dvd1 0 1
    obtain ⟨q₂₁, hq₂₁, hq₂₁_0⟩ := hcram_dvd1 2 0
    obtain ⟨q₂₂, hq₂₂, hq₂₂_0⟩ := hcram_dvd1 2 1
    rw [hq0] at hq₁₁_0 hq₁₂_0
    rw [hq2] at hq₂₁_0 hq₂₂_0
    have hv₁₁ : Polynomial.eval 0 q₁₁ = 2 := by
      have h : Polynomial.eval 0 q₁₁ = (1 + 1) + m * 0 := by simpa [pow_two] using hq₁₁_0
      rw [h]; ring
    have hv₁₂ : Polynomial.eval 0 q₁₂ = 0 := by simpa [pow_two] using hq₁₂_0
    have hv₂₁ : Polynomial.eval 0 q₂₁ = 0 := by simpa [pow_two] using hq₂₁_0
    have hv₂₂ : Polynomial.eval 0 q₂₂ = 2 * m := by
      have h : Polynomial.eval 0 q₂₂ = 0 + m * (1 + 1) := by simpa [pow_two] using hq₂₂_0
      rw [h]; ring
    have hw_dvd2 : ∀ (c : Fin 3) (v : K),
        ψ_m (quadJetW f c) = Polynomial.C v * Polynomial.X ^ 2 →
        ∃ p : Polynomial K, ψ_m (φ4 ((jacW f).det * MvPolynomial.X (Sum.inr c))) =
          Polynomial.X ^ 2 * p ∧ Polynomial.eval 0 p = v := fun c v hv ↦ by
      have hrem3 : HasMinDeg 3 (jetW f 4 c - quadJetW f c) := by
        rw [← homogeneousComponent_two_jetW hf (by decide : 1 ≤ 4) c,
          hasMinDeg_iff_homogeneousComponent]
        intro k hk; rw [map_sub]
        by_cases hk2 : k = 2
        · subst hk2; ext s; simp only [MvPolynomial.coeff_sub,
            MvPolynomial.coeff_homogeneousComponent]; split_ifs <;> simp
        · rw [(hasMinDeg_iff_homogeneousComponent 2 _).mp (hasMinDeg_jetW_two hf 4 c) k
            (by omega), zero_sub, neg_eq_zero]
          ext s; have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
          rw [MvPolynomial.coeff_homogeneousComponent, hz0]
          split_ifs with hs
          · by_contra hc0
            have h2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 (jetW f 4 c) hc0
            change (s.sum fun _ r ↦ r) = k at hs
            rw [Finsupp.weight_apply,
              show (s.sum fun l r ↦ r • (1 : Fin 2 → ℕ) l) = s.sum fun _ r ↦ r by simp] at h2
            omega
          · rfl
      obtain ⟨r_rem, hr_rem⟩ := hψ_minDeg hrem3
      have hjet_eq : ψ_m (jetW f 4 c) =
          Polynomial.X ^ 2 * (Polynomial.C v + Polynomial.X * r_rem) := by
        have h := congrArg ψ_m (sub_add_cancel (jetW f 4 c) (quadJetW f c)).symm
        rw [map_add, hr_rem, hv] at h
        rw [h]; ring
      let d_poly := ψ_m (φ4 (jacW f).det)
      have hd_0 : Polynomial.eval 0 d_poly = 1 := by
        rw [h0_eval, eval_zero_jacW_det hf]
      refine ⟨d_poly * (Polynomial.C v + Polynomial.X * r_rem), ?_, ?_⟩
      · rw [map_mul, map_mul, show φ4 (MvPolynomial.X (Sum.inr c)) = jetW f 4 c by simp [φ4],
          hjet_eq]
        ring
      · simp [hd_0]
    obtain ⟨p₁₀, hp₁₀, hp₁₀_0⟩ := hw_dvd2 0 1 (by rw [hq0]; simp [ψ_m])
    obtain ⟨p₂₀, hp₂₀, hp₂₀_0⟩ := hw_dvd2 2 (m ^ 2) (by rw [hq2]; simp [ψ_m, mul_pow])
    have hdet_exp : ψ_m (φ4 M_S.det) =
        Polynomial.X ^ 3 * (Polynomial.C (α + β * m) * (q₁₁ * q₂₂ - q₁₂ * q₂₁) -
          Polynomial.C α * (p₁₀ * q₂₂ - q₁₂ * p₂₀) +
          Polynomial.C β * (p₁₀ * q₂₁ - q₁₁ * p₂₀)) := by
      have hr00 : ψ_m (φ4 (C α * MvPolynomial.X (Sum.inl 0) +
          C β * MvPolynomial.X (Sum.inl 1))) = Polynomial.C (α + β * m) * Polynomial.X := by
        simp only [φ4, ψ_m, map_add, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
          Polynomial.algebraMap_eq, aeval_X, Sum.elim_inl, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      have hr01 : ψ_m (φ4 (C α)) = Polynomial.C α := by simp [φ4, ψ_m]
      have hr02 : ψ_m (φ4 (C β)) = Polynomial.C β := by simp [φ4, ψ_m]
      let A3 : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
        ![![Polynomial.C (α + β * m) * Polynomial.X, Polynomial.C α, Polynomial.C β],
          ![Polynomial.X ^ 2 * p₁₀, Polynomial.X * q₁₁, Polynomial.X * q₁₂],
          ![Polynomial.X ^ 2 * p₂₀, Polynomial.X * q₂₁, Polynomial.X * q₂₂]]
      have hM_map : (ψ_m.toRingHom.comp φ4.toRingHom).mapMatrix M_S = A3 :=
        Matrix.ext <| forall_fin3
          (forall_fin3 hr00 hr01 hr02)
          (forall_fin3 hp₁₀ hq₁₁ hq₁₂)
          (forall_fin3 hp₂₀ hq₂₁ hq₂₂)
      have hd_eq : ψ_m (φ4 M_S.det) =
          ((ψ_m.toRingHom.comp φ4.toRingHom).mapMatrix M_S).det := by
        rw [← RingHom.map_det]; rfl
      rw [hd_eq, hM_map, Matrix.det_fin_three]
      simp only [A3, Matrix.cons_val_zero, Matrix.cons_val_one,
        show ∀ a b c : Polynomial K, ![a, b, c] 2 = c from fun _ _ _ ↦ rfl,
        show ∀ r₀ r₁ r₂ : Fin 3 → Polynomial K, ![r₀, r₁, r₂] 2 = r₂ from fun _ _ _ ↦ rfl]
      ring
    rw [hdet_exp, show (4 : ℕ) = 3 + 1 from rfl, pow_succ] at hdvd4
    obtain ⟨u_quot, hu_quot⟩ := hdvd4
    have hX3_ne : (Polynomial.X : Polynomial K) ^ 3 ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
    have hR_eq : Polynomial.C (α + β * m) * (q₁₁ * q₂₂ - q₁₂ * q₂₁) -
          Polynomial.C α * (p₁₀ * q₂₂ - q₁₂ * p₂₀) +
          Polynomial.C β * (p₁₀ * q₂₁ - q₁₁ * p₂₀) = Polynomial.X * u_quot :=
      mul_left_cancel₀ hX3_ne (by linear_combination hu_quot)
    have hev0 := congrArg (Polynomial.eval 0) hR_eq
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, hv₁₁, hv₁₂, hv₂₁, hv₂₂, hp₁₀_0, hp₂₀_0] at hev0
    linear_combination hev0
  have h1 := hslope 1
  have hm1 := hslope (-1)
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hα_p_β : α + β = 0 := by
    have h : (2 : K) * (α + β) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h).resolve_left h2ne
  have hα_m_β : α - β = 0 := by
    have h : (2 : K) * (α - β) = 0 := by linear_combination -hm1
    exact (mul_eq_zero.mp h).resolve_left h2ne
  have hα0 : α = 0 :=
    (mul_eq_zero.mp (by linear_combination hα_p_β + hα_m_β : 2 * α = 0)).resolve_left h2ne
  have hβ0 : β = 0 :=
    (mul_eq_zero.mp (by linear_combination hα_p_β - hα_m_β : 2 * β = 0)).resolve_left h2ne
  exact hαβ_ne.elim (fun h ↦ h hα0) (fun h ↦ h hβ0)

/-- **Generic Avoidance of a Tangent Two-Plane**: given $v_0 \in \widehat{X} \setminus \{0\}$ of
second fundamental form rank $3$ and a $2$-dimensional subspace $S \le \widehat{T}_{[v_0]} X$
containing $v_0$, there exists $h_S \notin I(\widehat{X})$ such that $S \cap \widehat{T}_{[v]} X =
\{0\}$ for every $v \in \widehat{X} \setminus \{0\}$ with $h_S(v) \neq 0$. -/
theorem exists_poly_notMem_avoiding_two_plane {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X)
    {v₀ : Fin 6 → K} (hv₀C : v₀ ∈ Projectivization.affineCone X) (hv₀ : v₀ ≠ 0)
    (hrk : ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
      e (Pi.single 0 1) = v₀ →
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' →
      ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f → sffQuadRank K f = 3)
    {S : Submodule K (Fin 6 → K)}
    (hS_le : S ≤ Projectivization.affineTangentSpace X (Projectivization.mk K v₀ hv₀))
    (hS_dim : Module.finrank K S = 2) (hv₀S : v₀ ∈ S) :
    ∃ h_S : MvPolynomial (Fin 6) K,
      h_S ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) ∧
      ∀ v ∈ Projectivization.affineCone X, ∀ hv : v ≠ 0, eval v h_S ≠ 0 →
        S ⊓ Projectivization.affineTangentSpace X (Projectivization.mk K v hv) = ⊥ := by
  obtain ⟨e, f, he_v₀, he_T, hX', hf, hq0, _, hq2⟩ :=
    exists_rank_three_chart_at hX hv₀C hv₀ hrk
  let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
  let S' : Submodule K (Fin 6 → K) := S.map e.symm.toLinearMap
  have hS'_mem : ∀ z : Fin 6 → K, z ∈ S' ↔ e z ∈ S := fun z ↦ by
    simp only [S', Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simp [← hyz, hy],
      fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩⟩
  have hS'_dim : Module.finrank K S' = 2 := by
    rw [LinearEquiv.finrank_map_eq e.symm S, hS_dim]
  have he0_S' : Pi.single 0 (1 : K) ∈ S' := (hS'_mem _).mpr (he_v₀.symm ▸ hv₀S)
  have hS'_w0 : ∀ z ∈ S', z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z hz ↦
    (he_T z).mp (hS_le ((hS'_mem z).mp hz))
  obtain ⟨α, β, hαβ_ne, hαβ_S'⟩ :=
    exists_linear_rel_coord12_of_finrank_two hS'_dim he0_S'
  let M_S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2 ⊕ Fin 3) K) :=
    ![![C α * MvPolynomial.X (Sum.inl 0) + C β * MvPolynomial.X (Sum.inl 1), C α, C β],
      ![(jacW f).det * MvPolynomial.X (Sum.inr 0),
        cramerVec f 0 (Sum.inr 0), cramerVec f 1 (Sum.inr 0)],
      ![(jacW f).det * MvPolynomial.X (Sum.inr 2),
        cramerVec f 0 (Sum.inr 2), cramerVec f 1 (Sum.inr 2)]]
  have hMS_not_aff : M_S.det ∉ affIdeal K X' :=
    det_avoid_matrix_notMem_affIdeal hX' hf hq0 hq2 hαβ_ne
  have hΔ_not_aff : (jacW f).det ∉ affIdeal K X' := fun hm ↦ by
    have hv := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX')
    rw [aeval_eq_eval, eval_zero_jacW_det hf] at hv; exact one_ne_zero hv
  let Q_aff := (jacW f).det * M_S.det
  have hQ_not_aff : Q_aff ∉ affIdeal K X' := fun hm ↦
    ((isPrime_affIdeal hX').mem_or_mem hm).elim hΔ_not_aff hMS_not_aff
  let H' : MvPolynomial (Fin 6) K := MvPolynomial.X 0 * homogPoly Q_aff.totalDegree Q_aff
  have hH'_hom : H'.IsHomogeneous (1 + Q_aff.totalDegree) :=
    (isHomogeneous_X K 0).mul (isHomogeneous_homogPoly le_rfl)
  have hX0_not_I' : (MvPolynomial.X 0 : MvPolynomial (Fin 6) K) ∉
      MvPolynomial.vanishingIdeal K (Projectivization.affineCone X') := fun hm ↦ by
    have hv := MvPolynomial.mem_vanishingIdeal_iff.mp hm (Pi.single 0 1) hX'.2.1
    simp at hv
  have hhomQ_not_I' : homogPoly Q_aff.totalDegree Q_aff ∉
      MvPolynomial.vanishingIdeal K (Projectivization.affineCone X') := fun hm ↦ by
    have hdehom := (dehomAlgHom_mem_affIdeal_iff hX' (isHomogeneous_homogPoly le_rfl)).mpr hm
    rw [dehomAlgHom_homogPoly] at hdehom
    exact hQ_not_aff hdehom
  have hH'_not_I' : H' ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X') := fun hm ↦
    (hX'.1.2.2.1.mem_or_mem hm).elim hX0_not_I' hhomQ_not_I'
  let φ_inv : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
    aeval fun a ↦ ∑ b : Fin 6, C (e.symm (Pi.single b 1) a) * MvPolynomial.X b
  have hev_φ_inv : ∀ (x : Fin 6 → K) (P : MvPolynomial (Fin 6) K),
      eval x (φ_inv P) = eval (e.symm x) P := fun x P ↦ by
    have hx_eq : ∀ a : Fin 6, (∑ b : Fin 6, e.symm (Pi.single b 1) a * x b) = e.symm x a :=
      fun a ↦ by
        conv_rhs => rw [show x = ∑ b : Fin 6, x b • Pi.single b (1 : K) by
          ext b; simp [Pi.single_apply]]
        simp [mul_comm]
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp =>
      rw [map_mul, eval_mul, hp]; dsimp only [φ_inv]; rw [aeval_X]; simp [hx_eq a]
  let h_S : MvPolynomial (Fin 6) K := φ_inv H'
  have hh_S_not_I : h_S ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) := fun hm ↦
    hH'_not_I' <| MvPolynomial.mem_vanishingIdeal_iff.mpr fun z hz ↦ by
      rw [Projectivization.affineCone_image_map_linearEquiv] at hz
      obtain ⟨v, hvC, rfl⟩ := hz
      have hv := MvPolynomial.mem_vanishingIdeal_iff.mp hm v hvC
      rw [aeval_eq_eval] at hv ⊢
      change eval (e.symm v) H' = 0
      rw [← hev_φ_inv]; exact hv
  refine ⟨h_S, hh_S_not_I, fun v hvC hv hvh ↦ ?_⟩
  rw [eq_bot_iff]
  intro w ⟨hwS, hwT⟩
  rw [Submodule.mem_bot]
  by_contra hw0
  let z := e.symm v
  have hz_ev : eval z H' ≠ 0 := by rwa [← hev_φ_inv]
  have hz0 : z 0 ≠ 0 := fun h0 ↦ hz_ev (by change eval z (MvPolynomial.X 0 * _) = 0; simp [h0])
  let z' : Fin 6 → K := (z 0)⁻¹ • z
  let uw : Fin 2 ⊕ Fin 3 → K := fun k ↦ z' (liftIdx k)
  have hz'_lift : affLift uw = z' := funext <| forall_fin6
    (by change 1 = (z 0)⁻¹ * z 0; exact (inv_mul_cancel₀ hz0).symm)
    (affLift_liftIdx uw (Sum.inl 0))
    (affLift_liftIdx uw (Sum.inl 1))
    (affLift_liftIdx uw (Sum.inr 0))
    (affLift_liftIdx uw (Sum.inr 1))
    (affLift_liftIdx uw (Sum.inr 2))
  have hz_cone : z ∈ Projectivization.affineCone X' := by
    rw [Projectivization.affineCone_image_map_linearEquiv]
    exact ⟨v, hvC, rfl⟩
  have huw_chart : uw ∈ affChart X' := by
    change affLift uw ∈ Projectivization.affineCone X'
    rw [hz'_lift]
    exact Projectivization.smul_mem_affineCone (z 0)⁻¹ hz_cone
  have hz'_ev : eval (affLift uw) H' ≠ 0 := by
    rw [hz'_lift, hH'_hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz0)) hz_ev
  have hQ_uw : eval uw Q_aff ≠ 0 := by
    have heq : eval (affLift uw) H' = eval uw Q_aff := by
      change eval (affLift uw) (MvPolynomial.X 0 * homogPoly Q_aff.totalDegree Q_aff) = _
      rw [eval_mul, eval_X, affLift_zero_coord, one_mul, ← eval_dehomAlgHom,
        dehomAlgHom_homogPoly]
    rwa [← heq]
  rw [show Q_aff = (jacW f).det * M_S.det from rfl, eval_mul] at hQ_uw
  have hδ_uw : eval uw (jacW f).det ≠ 0 := left_ne_zero_of_mul hQ_uw
  have hMS_uw : eval uw M_S.det ≠ 0 := right_ne_zero_of_mul hQ_uw
  have hmk_eq : Projectivization.mk K (affLift uw) (affLift_ne_zero uw) =
      Projectivization.map e.symm.toLinearMap e.symm.injective (Projectivization.mk K v hv) := by
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨(z 0)⁻¹, hz'_lift.symm⟩
  let w' := e.symm w
  have hw'0 : w' ≠ 0 := e.symm.map_ne_zero_iff.mpr hw0
  have hw'S' : w' ∈ S' := (hS'_mem w').mpr (by rw [e.apply_symm_apply]; exact hwS)
  have hw'T' : w' ∈ Projectivization.affineTangentSpace X'
      (Projectivization.mk K (affLift uw) (affLift_ne_zero uw)) := by
    rw [hmk_eq, Projectivization.affineTangentSpace_image_map_linearEquiv]
    exact ⟨w, hwT, rfl⟩
  rw [affineTangentSpace_affLift_eq hX' hf huw_chart hδ_uw (affLift_ne_zero uw)] at hw'T'
  generalize hδ_def : eval uw (jacW f).det = δ at hδ_uw hw'T'
  let vtan : Fin 2 → Fin 6 → K := fun i ↦
    ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
      δ⁻¹ * eval uw (cramerVec f i (Sum.inr 0)),
      δ⁻¹ * eval uw (cramerVec f i (Sum.inr 1)),
      δ⁻¹ * eval uw (cramerVec f i (Sum.inr 2))]
  obtain ⟨c₀, v_rem, hv_rem, hw'_c₀⟩ := Submodule.mem_span_insert.mp hw'T'
  obtain ⟨c₁, v_rem2, hv_rem2, hv_rem_eq⟩ := Submodule.mem_span_insert.mp hv_rem
  obtain ⟨c₂, hv_rem2_eq⟩ := Submodule.mem_span_singleton.mp hv_rem2
  have hw'_exp : w' = c₀ • affLift uw + c₁ • vtan 0 + c₂ • vtan 1 := by
    rw [hw'_c₀, hv_rem_eq, ← hv_rem2_eq, add_assoc]
  have hc_ne0 : (![c₀, c₁, c₂] : Fin 3 → K) ≠ 0 := fun hc0 ↦ hw'0 <| by
    have h0 : c₀ = 0 := congrFun hc0 0
    have h1 : c₁ = 0 := congrFun hc0 1
    have h2 : c₂ = 0 := congrFun hc0 2
    rw [hw'_exp, h0, h1, h2]; simp
  have hmul0 : ((eval uw).mapMatrix M_S) *ᵥ ![c₀, c₁, c₂] = 0 := by
    have hinv_δ : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_uw
    have hw'12 := hαβ_S' w' hw'S'
    have hw'345 := hS'_w0 w' hw'S'
    have hw'1 : w' 1 = c₀ * uw (Sum.inl 0) + c₁ := by
      have hv01 : vtan 0 (liftIdx (Sum.inl 0)) = 1 := rfl
      have hv11 : vtan 1 (liftIdx (Sum.inl 0)) = 0 := rfl
      rw [hw'_exp, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        show (1 : Fin 6) = liftIdx (Sum.inl 0) from rfl, affLift_liftIdx, hv01, hv11]
      simp [smul_eq_mul]
    have hw'2 : w' 2 = c₀ * uw (Sum.inl 1) + c₂ := by
      have hv02 : vtan 0 (liftIdx (Sum.inl 1)) = 0 := rfl
      have hv12 : vtan 1 (liftIdx (Sum.inl 1)) = 1 := rfl
      rw [hw'_exp, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        show (2 : Fin 6) = liftIdx (Sum.inl 1) from rfl, affLift_liftIdx, hv02, hv12]
      simp [smul_eq_mul]
    have hw'3 : w' 3 = c₀ * uw (Sum.inr 0) +
        c₁ * (δ⁻¹ * eval uw (cramerVec f 0 (Sum.inr 0))) +
        c₂ * (δ⁻¹ * eval uw (cramerVec f 1 (Sum.inr 0))) := by
      rw [hw'_exp, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        show (3 : Fin 6) = liftIdx (Sum.inr 0) from rfl, affLift_liftIdx]
      rfl
    have hw'5 : w' 5 = c₀ * uw (Sum.inr 2) +
        c₁ * (δ⁻¹ * eval uw (cramerVec f 0 (Sum.inr 2))) +
        c₂ * (δ⁻¹ * eval uw (cramerVec f 1 (Sum.inr 2))) := by
      rw [hw'_exp, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        show (5 : Fin 6) = liftIdx (Sum.inr 2) from rfl, affLift_liftIdx]
      rfl
    rw [hw'1, hw'2] at hw'12
    have hrow1 : δ * w' 3 = 0 := by rw [hw'345.1, mul_zero]
    have hrow2 : δ * w' 5 = 0 := by rw [hw'345.2.2, mul_zero]
    rw [hw'3] at hrow1
    rw [hw'5] at hrow2
    refine funext <| forall_fin3 ?_ ?_ ?_
    · rw [mulVec, dotProduct, Fin.sum_univ_three]
      change eval uw (C α * MvPolynomial.X (Sum.inl 0) + C β * MvPolynomial.X (Sum.inl 1)) * c₀ +
          eval uw (C α) * c₁ + eval uw (C β) * c₂ = 0
      simp only [eval_add, eval_mul, eval_C, eval_X]
      linear_combination hw'12
    · rw [mulVec, dotProduct, Fin.sum_univ_three]
      change eval uw ((jacW f).det * MvPolynomial.X (Sum.inr 0)) * c₀ +
          eval uw (cramerVec f 0 (Sum.inr 0)) * c₁ +
          eval uw (cramerVec f 1 (Sum.inr 0)) * c₂ = 0
      rw [eval_mul, eval_X, hδ_def]
      linear_combination hrow1 - (c₁ * eval uw (cramerVec f 0 (Sum.inr 0)) +
        c₂ * eval uw (cramerVec f 1 (Sum.inr 0))) * hinv_δ
    · rw [mulVec, dotProduct, Fin.sum_univ_three]
      change eval uw ((jacW f).det * MvPolynomial.X (Sum.inr 2)) * c₀ +
          eval uw (cramerVec f 0 (Sum.inr 2)) * c₁ +
          eval uw (cramerVec f 1 (Sum.inr 2)) * c₂ = 0
      rw [eval_mul, eval_X, hδ_def]
      linear_combination hrow2 - (c₁ * eval uw (cramerVec f 0 (Sum.inr 2)) +
        c₂ * eval uw (cramerVec f 1 (Sum.inr 2))) * hinv_δ
  have hdet_mat : ((eval uw).mapMatrix M_S).det ≠ 0 := by rwa [← RingHom.map_det]
  exact hc_ne0 (Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmul0)

end AvoidTwoPlane

end PaperLib.AlgebraicGeometry.ProjectiveSpace
