module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.NullstellensatzCover
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.SmoothCover

/-!
# Normal Bundle Splitting and Veronese Transition

Two-chart `𝒪(d)` subspaces `compO0`, `compO1`, `compO01` in `RatFunc k` for nonzero polynomials
`F, G : k[X]`, elementary Euclidean-division Čech vanishing `H¹(ℙ¹, 𝒪(d)) = 0`, polynomial
regularity criteria, second-difference convolution inversion (`second_diff_conv` and
`conv_second_diff`), the unitriangular normal-bundle trivialization `q ↔ (u, v)`, the Veronese
3-term normal-bundle transition identity relating `compLocalGen0` and `compLocalGenLast` modulo
`I²`, and exact compatibility of `compLocalGen0` with `chartGlueEquiv`.

## Main declarations

* Two-chart line-bundle subspaces and Čech vanishing:
  - `PaperLib.AlgebraicGeometry.compO0`, `PaperLib.AlgebraicGeometry.compO1`,
    `PaperLib.AlgebraicGeometry.compO01`.
  - `PaperLib.AlgebraicGeometry.compO0_le_compO01`,
    `PaperLib.AlgebraicGeometry.compO1_le_compO01`.
  - `PaperLib.AlgebraicGeometry.poly_mem_compO0`, `PaperLib.AlgebraicGeometry.poly_mem_compO1`,
    `PaperLib.AlgebraicGeometry.exists_compO01_split`,
    `PaperLib.AlgebraicGeometry.mem_locAway_of_forall_regular`,
    `PaperLib.AlgebraicGeometry.natDegree_le_of_regular_at_inf`.
* Second-difference convolution and unitriangular normal-bundle trivialization:
  - `PaperLib.AlgebraicGeometry.second_diff_conv`,
    `PaperLib.AlgebraicGeometry.conv_second_diff`.
  - `PaperLib.AlgebraicGeometry.uFromQ`, `PaperLib.AlgebraicGeometry.vFromQ`,
    `PaperLib.AlgebraicGeometry.qFromU`, `PaperLib.AlgebraicGeometry.qFromV`.
  - `PaperLib.AlgebraicGeometry.qFromU_uFromQ`, `PaperLib.AlgebraicGeometry.uFromQ_qFromU`,
    `PaperLib.AlgebraicGeometry.qFromV_vFromQ`, `PaperLib.AlgebraicGeometry.vFromQ_qFromV`.
* Veronese transition and chart compatibility:
  - `PaperLib.AlgebraicGeometry.compLocalGen0_eq`,
    `PaperLib.AlgebraicGeometry.compLocalGenLast_eq`,
    `PaperLib.AlgebraicGeometry.qFromV_eq_qFromU_of_linearMap`.
  - `PaperLib.AlgebraicGeometry.chartGlueEquiv_homCoord`,
    `PaperLib.AlgebraicGeometry.chartGlueEquiv_compLin`,
    `PaperLib.AlgebraicGeometry.compLocalGen0_chartGlue_compat`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.AlgebraicGeometry

section TwoChartLineBundle

variable {k : Type*} [Field k]

/-- Sections of `𝒪_{ℙ¹}(d)` on `D(F)`: rational functions `P(X) / F(X)^N` with
`deg P ≤ deg F * N + d`. -/
@[expose] noncomputable def compO0 {F : k[X]} (hF : F ≠ 0) (d : ℕ) :
    Submodule k (RatFunc k) where
  carrier := {f | ∃ (P : k[X]) (N : ℕ), P.natDegree ≤ F.natDegree * N + d ∧
    f = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) F ^ N}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, N₁, h1, rfl⟩ ⟨P₂, N₂, h2, rfl⟩
    have hFrat : algebraMap k[X] (RatFunc k) F ≠ 0 := RatFunc.algebraMap_ne_zero hF
    refine ⟨P₁ * F ^ N₂ + P₂ * F ^ N₁, N₁ + N₂, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_pow, mul_comm N₂ F.natDegree]; nlinarith
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_pow, mul_comm N₁ F.natDegree]; nlinarith
    · simp only [map_add, map_mul, map_pow, pow_add]
      field_simp [hFrat]
  smul_mem' := by
    rintro c _ ⟨P, N, hP, rfl⟩
    refine ⟨Polynomial.C c * P, N, (Polynomial.natDegree_C_mul_le c P).trans hP, ?_⟩
    rw [Algebra.smul_def, map_mul, mul_div_assoc]; rfl

/-- Sections of `𝒪_{ℙ¹}(d)` on `D(G)`: rational functions `P(X) / G(X)^N` with
`deg P ≤ deg G * N + d`. -/
@[expose] noncomputable def compO1 {G : k[X]} (hG : G ≠ 0) (d : ℕ) :
    Submodule k (RatFunc k) :=
  compO0 hG d

/-- Sections of `𝒪_{ℙ¹}(d)` on `D(FG)`: rational functions `P(X) / (F(X)^N * G(X)^M)` with
`deg P ≤ deg F * N + deg G * M + d`. -/
@[expose] noncomputable def compO01 {F G : k[X]} (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    Submodule k (RatFunc k) where
  carrier := {f | ∃ (P : k[X]) (N M : ℕ),
    P.natDegree ≤ F.natDegree * N + G.natDegree * M + d ∧
    f = algebraMap k[X] (RatFunc k) P /
      (algebraMap k[X] (RatFunc k) F ^ N * algebraMap k[X] (RatFunc k) G ^ M)}
  zero_mem' := ⟨0, 0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, N₁, M₁, h1, rfl⟩ ⟨P₂, N₂, M₂, h2, rfl⟩
    have hFrat : algebraMap k[X] (RatFunc k) F ≠ 0 := RatFunc.algebraMap_ne_zero hF
    have hGrat : algebraMap k[X] (RatFunc k) G ≠ 0 := RatFunc.algebraMap_ne_zero hG
    refine ⟨P₁ * F ^ N₂ * G ^ M₂ + P₂ * F ^ N₁ * G ^ M₁, N₁ + N₂, M₁ + M₂, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h1' := Polynomial.natDegree_mul_le (p := P₁) (q := F ^ N₂)
        rw [Polynomial.natDegree_pow, mul_comm N₂ F.natDegree] at h1'
        rw [Polynomial.natDegree_pow, mul_comm M₂ G.natDegree]; nlinarith
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h2' := Polynomial.natDegree_mul_le (p := P₂) (q := F ^ N₁)
        rw [Polynomial.natDegree_pow, mul_comm N₁ F.natDegree] at h2'
        rw [Polynomial.natDegree_pow, mul_comm M₁ G.natDegree]; nlinarith
    · simp only [map_add, map_mul, map_pow, pow_add]
      field_simp [hFrat, hGrat]
  smul_mem' := by
    rintro c _ ⟨P, N, M, hP, rfl⟩
    refine ⟨Polynomial.C c * P, N, M, (Polynomial.natDegree_C_mul_le c P).trans hP, ?_⟩
    rw [Algebra.smul_def, map_mul, mul_div_assoc]; rfl

/-- Every section in `compO0 hF d` restricts to a section in `compO01 hF hG d`. -/
theorem compO0_le_compO01 {F G : k[X]} (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    compO0 hF d ≤ compO01 hF hG d := by
  rintro f ⟨P, N, hdeg, rfl⟩
  exact ⟨P, N, 0, by simpa using hdeg, by simp⟩

/-- Every section in `compO1 hG d` restricts to a section in `compO01 hF hG d`. -/
theorem compO1_le_compO01 {F G : k[X]} (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    compO1 hG d ≤ compO01 hF hG d := by
  rintro f ⟨P, M, hdeg, rfl⟩
  exact ⟨P, 0, M, by simpa using hdeg, by simp⟩

/-- Every polynomial of degree at most `d` defines a section in `compO0 hF d`. -/
theorem poly_mem_compO0 {F : k[X]} (hF : F ≠ 0) {d : ℕ} {P : k[X]} (hdeg : P.natDegree ≤ d) :
    algebraMap k[X] (RatFunc k) P ∈ compO0 hF d :=
  ⟨P, 0, by simpa using hdeg, by simp⟩

/-- Every polynomial of degree at most `d` defines a section in `compO1 hG d`. -/
theorem poly_mem_compO1 {G : k[X]} (hG : G ≠ 0) {d : ℕ} {P : k[X]} (hdeg : P.natDegree ≤ d) :
    algebraMap k[X] (RatFunc k) P ∈ compO1 hG d :=
  poly_mem_compO0 hG hdeg

/-- Elementary Čech `H¹(ℙ¹, 𝒪(d)) = 0` for all `d ≥ 0` on a two-chart cover `D(F), D(G)` by
coprime nonzero polynomials `F, G : k[X]`, proved via Bézout and Euclidean division. -/
theorem exists_compO01_split {F G : k[X]} (hF : F ≠ 0) (hG : G ≠ 0) (hcop : IsCoprime F G)
    (d : ℕ) {q : RatFunc k} (hq : q ∈ compO01 hF hG d) :
    ∃ q₀ ∈ compO0 hF d, ∃ q₁ ∈ compO1 hG d, q = q₀ - q₁ := by
  rcases hq with ⟨H, N, M, hdegH, rfl⟩
  have hFN0 : F ^ N ≠ 0 := pow_ne_zero N hF
  have hGM0 : G ^ M ≠ 0 := pow_ne_zero M hG
  have hFN_rat : algebraMap k[X] (RatFunc k) F ^ N ≠ 0 :=
    pow_ne_zero N (RatFunc.algebraMap_ne_zero hF)
  have hGM_rat : algebraMap k[X] (RatFunc k) G ^ M ≠ 0 :=
    pow_ne_zero M (RatFunc.algebraMap_ne_zero hG)
  obtain ⟨A, B, hAB⟩ := hcop.pow (m := N) (n := M)
  let Q : k[X] := (H * B) / (F ^ N)
  let R : k[X] := (H * B) % (F ^ N)
  have hdiv : F ^ N * Q + R = H * B := EuclideanDomain.div_add_mod (H * B) (F ^ N)
  have hR_deg : R.natDegree ≤ F.natDegree * N + d := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hlt : R.natDegree < (F ^ N).natDegree :=
        Polynomial.natDegree_lt_natDegree hR0 (EuclideanDomain.mod_lt (H * B) hFN0)
      rw [Polynomial.natDegree_pow, mul_comm N F.natDegree] at hlt
      omega
  let P₁ : k[X] := -(H * A + Q * G ^ M)
  have hcomb : R * G ^ M - P₁ * F ^ N = H := by
    dsimp only [P₁]
    calc R * G ^ M - -(H * A + Q * G ^ M) * F ^ N
        = (F ^ N * Q + R) * G ^ M + H * (A * F ^ N) := by ring
      _ = (H * B) * G ^ M + H * (A * F ^ N) := by rw [hdiv]
      _ = H * (A * F ^ N + B * G ^ M) := by ring
      _ = H := by rw [hAB, mul_one]
  have hP₁_deg : P₁.natDegree ≤ G.natDegree * M + d := by
    by_cases hP10 : P₁ = 0
    · simp [hP10]
    · have hprod : (P₁ * F ^ N).natDegree = P₁.natDegree + F.natDegree * N := by
        rw [Polynomial.natDegree_mul hP10 hFN0, Polynomial.natDegree_pow, mul_comm N F.natDegree]
      have hsub : P₁ * F ^ N = R * G ^ M - H := by linear_combination -hcomb
      have hle : (P₁ * F ^ N).natDegree ≤ F.natDegree * N + G.natDegree * M + d := by
        rw [hsub]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hdegH)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_pow, mul_comm M G.natDegree]; nlinarith
      nlinarith
  refine ⟨algebraMap k[X] (RatFunc k) R / algebraMap k[X] (RatFunc k) F ^ N,
    ⟨R, N, hR_deg, rfl⟩,
    algebraMap k[X] (RatFunc k) P₁ / algebraMap k[X] (RatFunc k) G ^ M,
    ⟨P₁, M, hP₁_deg, rfl⟩, ?_⟩
  have hrat := congrArg (algebraMap k[X] (RatFunc k)) hcomb
  simp only [map_sub, map_mul, map_pow] at hrat
  rw [← hrat]
  field_simp [hFN_rat, hGM_rat]

/-- Over an algebraically closed field, a rational function regular at every non-root of `D ≠ 0`
has denominator dividing a power of `D`. -/
theorem mem_locAway_of_forall_regular [IsAlgClosed k] {D : k[X]} (hD0 : D ≠ 0) {x : RatFunc k}
    (hreg : ∀ z : k, D.eval z ≠ 0 → ∃ P Q : k[X], Q.eval z ≠ 0 ∧
      x = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) :
    ∃ (P₀ : k[X]) (N : ℕ),
      x = algebraMap k[X] (RatFunc k) P₀ / algebraMap k[X] (RatFunc k) D ^ N := by
  classical
  have hfrac : ∃ A B : k[X], B ≠ 0 ∧
      x = algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B := by
    refine ⟨x.num, x.denom, x.denom_ne_zero, ?_⟩
    exact (RatFunc.num_div_denom x).symm
  obtain ⟨A, B, hB0, hx⟩ := hfrac
  let g := EuclideanDomain.gcd A B
  have hg0 : g ≠ 0 := fun h ↦ hB0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right A B))
  obtain ⟨A₀, hA⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B₀, hB⟩ := EuclideanDomain.gcd_dvd_right A B
  have hB₀0 : B₀ ≠ 0 := fun h ↦ hB0 (by rw [hB, h, mul_zero])
  have hx₀ : x = algebraMap k[X] (RatFunc k) A₀ / algebraMap k[X] (RatFunc k) B₀ := by
    have hA' : algebraMap k[X] (RatFunc k) A =
        algebraMap k[X] (RatFunc k) g * algebraMap k[X] (RatFunc k) A₀ := by
      rw [← map_mul]; exact congrArg (algebraMap k[X] (RatFunc k)) hA
    have hB' : algebraMap k[X] (RatFunc k) B =
        algebraMap k[X] (RatFunc k) g * algebraMap k[X] (RatFunc k) B₀ := by
      rw [← map_mul]; exact congrArg (algebraMap k[X] (RatFunc k)) hB
    rw [hx, hA', hB']
    exact mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hg0)
  have hcop : IsCoprime A₀ B₀ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA A B * A₀ + EuclideanDomain.gcdB A B * B₀)
        = (g * A₀) * EuclideanDomain.gcdA A B + (g * B₀) * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA, ← hB]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hroots : ∀ z : k, B₀.eval z = 0 → D.eval z = 0 := by
    intro z hBz
    by_contra hDz
    obtain ⟨P, Q, hQz, hPQ⟩ := hreg z hDz
    have hQ0 : Q ≠ 0 := fun h ↦ hQz (by simp [h])
    have heq_rat : algebraMap k[X] (RatFunc k) (A₀ * Q) =
        algebraMap k[X] (RatFunc k) (P * B₀) := by
      rw [map_mul, map_mul]
      have h1 : algebraMap k[X] (RatFunc k) A₀ / algebraMap k[X] (RatFunc k) B₀ =
          algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := hx₀.symm.trans hPQ
      have hB₀_rat : algebraMap k[X] (RatFunc k) B₀ ≠ 0 := RatFunc.algebraMap_ne_zero hB₀0
      have hQ_rat : algebraMap k[X] (RatFunc k) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ0
      exact (div_eq_div_iff hB₀_rat hQ_rat).mp h1
    have heq : A₀ * Q = P * B₀ := IsFractionRing.injective k[X] (RatFunc k) heq_rat
    have heval := congrArg (Polynomial.eval z) heq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hBz, mul_zero] at heval
    have hAz : A₀.eval z = 0 := (mul_eq_zero.mp heval).resolve_right hQz
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Polynomial.eval z) huv
    simp [hAz, hBz] at h1
  have hdvd_pow : ∀ (n : ℕ) (p : k[X]), p.natDegree ≤ n → p ≠ 0 →
      (∀ z : k, p.eval z = 0 → D.eval z = 0) → p ∣ D ^ n := by
    intro n
    induction n with
    | zero =>
      intro p hdeg hp0 _
      have h0 : p.degree = 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, Nat.eq_zero_of_le_zero hdeg]; rfl
      exact (Polynomial.isUnit_iff_degree_eq_zero.mpr h0).dvd
    | succ n ih =>
      intro p hdeg hp0 hr
      by_cases h0 : p.natDegree = 0
      · have hd : p.degree = 0 := by rw [Polynomial.degree_eq_natDegree hp0, h0]; rfl
        exact (Polynomial.isUnit_iff_degree_eq_zero.mpr hd).dvd
      · have hgt : 0 < p.degree := by
          rw [Polynomial.degree_eq_natDegree hp0]
          exact_mod_cast Nat.pos_of_ne_zero h0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (ne_of_gt hgt)
        have hDz : D.eval z = 0 := hr z (Polynomial.IsRoot.def.mp hz)
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [hq, h, mul_zero])
        have hqdeg : q.natDegree ≤ n := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hq0,
            Polynomial.natDegree_X_sub_C] at this
          omega
        have hq_hr : ∀ w : k, q.eval w = 0 → D.eval w = 0 := fun w hw ↦
          hr w (by rw [hq, Polynomial.eval_mul, hw, mul_zero])
        have h1 : Polynomial.X - Polynomial.C z ∣ D := Polynomial.dvd_iff_isRoot.mpr hDz
        have h2 : q ∣ D ^ n := ih q hqdeg hq0 hq_hr
        rw [hq, pow_succ']
        exact mul_dvd_mul h1 h2
  obtain ⟨C₀, hC₀⟩ := hdvd_pow B₀.natDegree B₀ le_rfl hB₀0 hroots
  refine ⟨A₀ * C₀, B₀.natDegree, ?_⟩
  rw [hx₀, ← map_pow, hC₀, map_mul, map_mul]
  have hC₀0 : C₀ ≠ 0 := fun h ↦ pow_ne_zero B₀.natDegree hD0 (by rw [hC₀, h, mul_zero])
  have hC₀_rat : algebraMap k[X] (RatFunc k) C₀ ≠ 0 := RatFunc.algebraMap_ne_zero hC₀0
  exact (mul_div_mul_right _ _ hC₀_rat).symm

/-- Degree bound at infinity: if `P / (F^N * G^M) = X^d * Q(X⁻¹) / R(X⁻¹)` with `R(0) ≠ 0` and
`F, G ≠ 0`, then `deg P ≤ deg F * N + deg G * M + d`. -/
theorem natDegree_le_of_regular_at_inf {F G : k[X]} (hF0 : F ≠ 0) (hG0 : G ≠ 0) (d N M : ℕ)
    {P Q R : k[X]} (hR0 : R.eval 0 ≠ 0)
    (heq : algebraMap k[X] (RatFunc k) P /
        (algebraMap k[X] (RatFunc k) F ^ N * algebraMap k[X] (RatFunc k) G ^ M) =
      algebraMap k[X] (RatFunc k) (Polynomial.X ^ d) *
        (Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) Q /
          Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) R)) :
    P.natDegree ≤ F.natDegree * N + G.natDegree * M + d := by
  by_cases hP0 : P = 0
  · simp [hP0]
  let K : ℕ := max Q.natDegree R.natDegree
  let revPoly : k[X] → k[X] := fun p ↦
    ∑ a ∈ Finset.range (K + 1), Polynomial.C (p.coeff a) * Polynomial.X ^ (K - a)
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hrev_aeval : ∀ p : k[X], p.natDegree ≤ K →
      t ^ K * Polynomial.aeval t⁻¹ p = algebraMap k[X] (RatFunc k) (revPoly p) := fun p hp ↦ by
    dsimp only [revPoly]
    rw [Polynomial.aeval_eq_sum_range' (n := K + 1) (Nat.lt_succ_of_le hp), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [map_mul, map_pow, Algebra.smul_def, inv_pow]
    change t ^ K * (algebraMap k (RatFunc k) (p.coeff a) * (t ^ a)⁻¹) =
      algebraMap k (RatFunc k) (p.coeff a) * t ^ (K - a)
    rw [show t ^ K = t ^ (K - a) * t ^ a by rw [← pow_add, Nat.sub_add_cancel haK]]
    field_simp [pow_ne_zero a ht0]
  have hQ_deg : (revPoly Q).natDegree ≤ K := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.sub_le K a
  have hR_coeffK : (revPoly R).coeff K ≠ 0 := by
    dsimp only [revPoly]
    simp_rw [← Polynomial.lcoeff_apply]
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_zero_eq_eval_zero, hR0]
    · intro a ha ha0
      have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : K ≠ K - a := by omega
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) hnot
  have hR_deg : (revPoly R).natDegree = K := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hR_coeffK)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]; exact Nat.sub_le K a
  have hRrev0 : revPoly R ≠ 0 := fun h0 ↦ hR_coeffK (by simp [h0])
  have hdiv_rev : Polynomial.aeval t⁻¹ Q / Polynomial.aeval t⁻¹ R =
      algebraMap k[X] (RatFunc k) (revPoly Q) / algebraMap k[X] (RatFunc k) (revPoly R) := by
    rw [← hrev_aeval Q (le_max_left _ _), ← hrev_aeval R (le_max_right _ _)]
    exact (mul_div_mul_left _ _ (pow_ne_zero K ht0)).symm
  rw [hdiv_rev] at heq
  have hF : algebraMap k[X] (RatFunc k) F ^ N ≠ 0 := pow_ne_zero N (RatFunc.algebraMap_ne_zero hF0)
  have hG : algebraMap k[X] (RatFunc k) G ^ M ≠ 0 := pow_ne_zero M (RatFunc.algebraMap_ne_zero hG0)
  have hR_rat : algebraMap k[X] (RatFunc k) (revPoly R) ≠ 0 := RatFunc.algebraMap_ne_zero hRrev0
  have hpoly_rat : algebraMap k[X] (RatFunc k) (P * revPoly R) =
      algebraMap k[X] (RatFunc k) (Polynomial.X ^ d * revPoly Q * F ^ N * G ^ M) := by
    simp only [map_mul, map_pow]
    rw [← mul_div_assoc] at heq
    have hmul := (div_eq_div_iff (mul_ne_zero hF hG) hR_rat).mp heq
    rw [map_pow] at hmul
    linear_combination hmul
  have hpoly : P * revPoly R = Polynomial.X ^ d * revPoly Q * F ^ N * G ^ M :=
    IsFractionRing.injective k[X] (RatFunc k) hpoly_rat
  have hLHS : (P * revPoly R).natDegree = P.natDegree + K := by
    rw [Polynomial.natDegree_mul hP0 hRrev0, hR_deg]
  have hRHS : (Polynomial.X ^ d * revPoly Q * F ^ N * G ^ M).natDegree ≤
      d + K + F.natDegree * N + G.natDegree * M := by
    have h1 := Polynomial.natDegree_mul_le
      (p := Polynomial.X ^ d * revPoly Q * F ^ N) (q := G ^ M)
    have h2 := Polynomial.natDegree_mul_le
      (p := Polynomial.X ^ d * revPoly Q) (q := F ^ N)
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ d) (q := revPoly Q)
    rw [Polynomial.natDegree_pow, mul_comm M G.natDegree] at h1
    rw [Polynomial.natDegree_pow, mul_comm N F.natDegree] at h2
    rw [Polynomial.natDegree_X_pow] at h3
    nlinarith
  rw [hpoly] at hLHS
  nlinarith

end TwoChartLineBundle

section VeroneseTransition

open _root_.AlgebraicGeometry

variable {k : Type*} [Field k] {r s : ℕ}

/-- Convert normalized `𝒪(r + 2)` coordinates `q : Fin (r - 1) → RatFunc k` into `compLocalGen0`
normal coordinates `u` via the unitriangular formula
`u_b = ∑_{a=0}^b (b - a + 1) * t^(b - a) * q_{r - 2 - a}`. -/
@[expose] noncomputable def uFromQ (t : RatFunc k) (q : Fin (r - 1) → RatFunc k) :
    Fin (r - 1) → RatFunc k :=
  fun b ↦ ∑ a ∈ (Finset.range (b.val + 1)).attach,
    ((b.val - a.1 + 1 : ℕ) : RatFunc k) * t ^ (b.val - a.1) *
      q ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩

/-- Convert normalized `𝒪(r + 2)` coordinates `q : Fin (r - 1) → RatFunc k` into
`compLocalGenLast` normal coordinates `v` via
`v_j = ∑_{a=0}^j (j - a + 1) * t⁻¹^(j - a + r + 2) * q_a`. -/
@[expose] noncomputable def vFromQ (t : RatFunc k) (q : Fin (r - 1) → RatFunc k) :
    Fin (r - 1) → RatFunc k :=
  fun j ↦ ∑ a ∈ (Finset.range (j.val + 1)).attach,
    ((j.val - a.1 + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (j.val - a.1 + r + 2) *
      q ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩

/-- Inverse of `uFromQ`: second difference `q_j = u_{r-2-j} - 2 * t * u_{r-3-j} + t^2 * u_{r-4-j}`
(with out-of-range `u` treated as `0`). -/
@[expose] noncomputable def qFromU (t : RatFunc k) (u : Fin (r - 1) → RatFunc k) :
    Fin (r - 1) → RatFunc k :=
  let uPad : ℕ → RatFunc k := fun m ↦
    if h : 2 ≤ m ∧ m ≤ r then u ⟨m - 2, by omega⟩ else 0
  fun j ↦ uPad (r - j.val) - 2 * t * uPad (r - 1 - j.val) + t ^ 2 * uPad (r - 2 - j.val)

/-- Inverse of `vFromQ`: second difference in `s = t⁻¹` on `y_j = t^(r+2) * v_j`:
`q_j = y_j - 2 * t⁻¹ * y_{j-1} + t⁻² * y_{j-2}`. -/
@[expose] noncomputable def qFromV (t : RatFunc k) (v : Fin (r - 1) → RatFunc k) :
    Fin (r - 1) → RatFunc k :=
  let yPad : ℕ → RatFunc k := fun m ↦
    if h : 2 ≤ m ∧ m ≤ r then t ^ (r + 2) * v ⟨m - 2, by omega⟩ else 0
  fun j ↦ yPad (j.val + 2) - 2 * t⁻¹ * yPad (j.val + 1) + t⁻¹ ^ 2 * yPad j.val

/-- Algebraic second-difference inversion: if `w_n = ∑_{a=0}^n (n - a + 1) * x^(n - a) * c_a`,
then `w_n - 2 * x * w_{n-1} + x^2 * w_{n-2} = c_n`. -/
theorem second_diff_conv {R : Type*} [CommRing R] (x : R) (c : ℕ → R) :
    let w : ℕ → R := fun m ↦
      if m < 2 then 0
      else ∑ a ∈ Finset.range (m - 1), ((m - 2 - a + 1 : ℕ) : R) * x ^ (m - 2 - a) * c a
    ∀ n : ℕ, w (n + 2) - 2 * x * w (n + 1) + x ^ 2 * w n = c n := by
  intro w n
  cases n with
  | zero =>
    simp [w]
  | succ n =>
    cases n with
    | zero =>
      simp only [w, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    | succ n =>
      change w (n + 4) - 2 * x * w (n + 3) + x ^ 2 * w (n + 2) = c (n + 2)
      have h0 : ¬ (n + 2 < 2) := by omega
      have h1 : ¬ (n + 3 < 2) := by omega
      have h2 : ¬ (n + 4 < 2) := by omega
      dsimp only [w]
      simp only [h0, h1, h2, ↓reduceIte]
      have hs0 : n + 2 - 1 = n + 1 := by omega
      have hs1 : n + 3 - 1 = n + 2 := by omega
      have hs2 : n + 4 - 1 = n + 3 := by omega
      rw [hs0, hs1, hs2, Finset.sum_range_succ _ (n + 2),
        Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1)]
      have hbody : ∑ a ∈ Finset.range (n + 1),
          ((((n + 4 - 2 - a + 1 : ℕ) : R) * x ^ (n + 4 - 2 - a) * c a -
            2 * x * (((n + 3 - 2 - a + 1 : ℕ) : R) * x ^ (n + 3 - 2 - a) * c a)) +
            x ^ 2 * (((n + 2 - 2 - a + 1 : ℕ) : R) * x ^ (n + 2 - 2 - a) * c a)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have e0 : n + 2 - 2 - a = n - a := by omega
        have e1 : n + 3 - 2 - a = n - a + 1 := by omega
        have e2 : n + 4 - 2 - a = n - a + 2 := by omega
        rw [e0, e1, e2]
        push_cast
        rw [pow_add, pow_add, pow_one]
        ring
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hbody
      have htail :
          ((n + 4 - 2 - (n + 1) + 1 : ℕ) : R) * x ^ (n + 4 - 2 - (n + 1)) * c (n + 1) +
            ((n + 4 - 2 - (n + 2) + 1 : ℕ) : R) * x ^ (n + 4 - 2 - (n + 2)) * c (n + 2) -
            2 * x * (((n + 3 - 2 - (n + 1) + 1 : ℕ) : R) * x ^ (n + 3 - 2 - (n + 1)) * c (n + 1)) =
            c (n + 2) := by
        have ea : n + 4 - 2 - (n + 1) = 1 := by omega
        have eb : n + 4 - 2 - (n + 2) = 0 := by omega
        have ec : n + 3 - 2 - (n + 1) = 0 := by omega
        rw [ea, eb, ec]
        norm_num
      linear_combination hbody + htail

/-- Inverse of `second_diff_conv`: recovering `w` from its second difference `c`. -/
theorem conv_second_diff {R : Type*} [CommRing R] (x : R) (w : ℕ → R)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1),
      ((n - a + 1 : ℕ) : R) * x ^ (n - a) *
        (w (a + 2) - 2 * x * w (a + 1) + x ^ 2 * w a) = w (n + 2) := by
  let c : ℕ → R := fun a ↦ w (a + 2) - 2 * x * w (a + 1) + x ^ 2 * w a
  let S : ℕ → R := fun k ↦
    ∑ a ∈ Finset.range (k + 1), ((k - a + 1 : ℕ) : R) * x ^ (k - a) * c a
  have hrec : ∀ k : ℕ, S (k + 2) - 2 * x * S (k + 1) + x ^ 2 * S k = c (k + 2) := fun k ↦ by
    have h := second_diff_conv x c (k + 2)
    simpa [S] using h
  intro n
  change S n = w (n + 2)
  induction n using Nat.strong_induction_on with
  | ind k ihk =>
    cases k with
    | zero => simp [S, c, hw0, hw1]
    | succ k =>
      cases k with
      | zero =>
        simp only [S, c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, hw0, hw1]
        norm_num
      | succ k =>
        have h1 := ihk (k + 1) (by omega)
        have h0 := ihk k (by omega)
        have hr := hrec k
        dsimp only [c] at hr
        rw [h1, h0] at hr
        linear_combination hr

/-- `qFromU` is a left inverse to `uFromQ`. -/
@[simp, grind =]
theorem qFromU_uFromQ (t : RatFunc k) (q : Fin (r - 1) → RatFunc k) :
    qFromU t (uFromQ t q) = q := by
  ext j
  by_cases hr : 2 ≤ r
  · let c : ℕ → RatFunc k := fun a ↦
      if h : a < r - 1 then q ⟨r - 2 - a, by omega⟩ else 0
    let w : ℕ → RatFunc k := fun m ↦
      if m < 2 then 0
      else ∑ a ∈ Finset.range (m - 1), ((m - 2 - a + 1 : ℕ) : RatFunc k) * t ^ (m - 2 - a) * c a
    have hmatch : ∀ m : ℕ, m ≤ r →
        (if h : 2 ≤ m ∧ m ≤ r then uFromQ t q ⟨m - 2, by omega⟩ else 0) = w m := fun m hm ↦ by
      by_cases h2 : 2 ≤ m
      · have hnot : ¬ (m < 2) := by omega
        simp only [h2, hm, and_self, ↓reduceDIte, w, hnot, ↓reduceIte, uFromQ]
        have hsub : m - 2 + 1 = m - 1 := by omega
        have hsum : ∑ a ∈ (Finset.range (m - 2 + 1)).attach,
              ((m - 2 - a.1 + 1 : ℕ) : RatFunc k) * t ^ (m - 2 - a.1) *
                q ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩ =
            ∑ a ∈ (Finset.range (m - 2 + 1)).attach,
              ((m - 2 - a.1 + 1 : ℕ) : RatFunc k) * t ^ (m - 2 - a.1) * c a.1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have ha_lt : a.1 < r - 1 := by have := Finset.mem_range.mp a.2; omega
          simp [c, ha_lt]
        rw [hsum, Finset.sum_attach (Finset.range (m - 2 + 1))
          (fun a ↦ ((m - 2 - a + 1 : ℕ) : RatFunc k) * t ^ (m - 2 - a) * c a), hsub]
      · have hlt : m < 2 := by omega
        simp only [h2, false_and, ↓reduceDIte, w, hlt, ↓reduceIte]
    have hj := second_diff_conv t c (r - 2 - j.val)
    have e2 : r - 2 - j.val + 2 = r - j.val := by omega
    have e1 : r - 2 - j.val + 1 = r - 1 - j.val := by omega
    dsimp only [qFromU]
    rw [hmatch (r - j.val) (by omega), hmatch (r - 1 - j.val) (by omega),
      hmatch (r - 2 - j.val) (by omega), ← e2, ← e1, hj]
    dsimp only [c]
    have hlt : r - 2 - j.val < r - 1 := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  · exact absurd j.isLt (by omega)

/-- `uFromQ` is a left inverse to `qFromU`. -/
@[simp, grind =]
theorem uFromQ_qFromU (t : RatFunc k) (u : Fin (r - 1) → RatFunc k) :
    uFromQ t (qFromU t u) = u := by
  ext b
  by_cases hr : 2 ≤ r
  · let w : ℕ → RatFunc k := fun m ↦
      if h : 2 ≤ m ∧ m ≤ r then u ⟨m - 2, by omega⟩ else 0
    have hw0 : w 0 = 0 := by simp [w]
    have hw1 : w 1 = 0 := by simp [w]
    have hconv := conv_second_diff t w hw0 hw1 b.val
    have hwb : w (b.val + 2) = u b := by
      have h1 : 2 ≤ b.val + 2 ∧ b.val + 2 ≤ r := by omega
      simp only [w, h1]
      rfl
    rw [← hwb, ← hconv]
    dsimp only [uFromQ]
    rw [← Finset.sum_attach (Finset.range (b.val + 1)) (fun a ↦
      ((b.val - a + 1 : ℕ) : RatFunc k) * t ^ (b.val - a) *
        (w (a + 2) - 2 * t * w (a + 1) + t ^ 2 * w a))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    dsimp only [qFromU, w]
    have ha_lt : a.1 ≤ b.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)
    have e0 : r - (r - 2 - a.1) = a.1 + 2 := by omega
    have e1 : r - 1 - (r - 2 - a.1) = a.1 + 1 := by omega
    have e2 : r - 2 - (r - 2 - a.1) = a.1 := by omega
    rw [e0, e1, e2]
  · exact absurd b.isLt (by omega)

/-- `qFromV` is a left inverse to `vFromQ` for any nonzero `t : RatFunc k`. -/
@[simp, grind =]
theorem qFromV_vFromQ {t : RatFunc k} (ht : t ≠ 0) (q : Fin (r - 1) → RatFunc k) :
    qFromV t (vFromQ t q) = q := by
  ext j
  by_cases hr : 2 ≤ r
  · let c : ℕ → RatFunc k := fun a ↦ if h : a < r - 1 then q ⟨a, h⟩ else 0
    let w : ℕ → RatFunc k := fun m ↦
      if m < 2 then 0
      else ∑ a ∈ Finset.range (m - 1), ((m - 2 - a + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (m - 2 - a) * c a
    have hmatch : ∀ m : ℕ, m ≤ r →
        (if h : 2 ≤ m ∧ m ≤ r then t ^ (r + 2) * vFromQ t q ⟨m - 2, by omega⟩ else 0) = w m := by
      intro m hm
      by_cases h2 : 2 ≤ m
      · have hnot : ¬ (m < 2) := by omega
        simp only [h2, hm, and_self, ↓reduceDIte, w, hnot, ↓reduceIte, vFromQ, Finset.mul_sum]
        have hsub : m - 2 + 1 = m - 1 := by omega
        have hsum : ∑ a ∈ (Finset.range (m - 2 + 1)).attach,
              t ^ (r + 2) * (((m - 2 - a.1 + 1 : ℕ) : RatFunc k) *
                t⁻¹ ^ (m - 2 - a.1 + r + 2) *
                q ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) =
            ∑ a ∈ (Finset.range (m - 2 + 1)).attach,
              ((m - 2 - a.1 + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (m - 2 - a.1) * c a.1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have ha_lt : a.1 < r - 1 := by have := Finset.mem_range.mp a.2; omega
          simp only [c, ha_lt, ↓reduceDIte]
          rw [show m - 2 - a.1 + r + 2 = (m - 2 - a.1) + (r + 2) by omega, pow_add, inv_pow]
          have hc : t ^ (r + 2) * (t ^ (r + 2))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (r + 2) ht)
          linear_combination ((m - 2 - a.1 + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (m - 2 - a.1) *
            q ⟨a.1, ha_lt⟩ * hc
        rw [hsum, Finset.sum_attach (Finset.range (m - 2 + 1))
          (fun a ↦ ((m - 2 - a + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (m - 2 - a) * c a), hsub]
      · have hlt : m < 2 := by omega
        simp only [h2, false_and, ↓reduceDIte, w, hlt, ↓reduceIte]
    have hj := second_diff_conv t⁻¹ c j.val
    dsimp only [qFromV]
    rw [hmatch (j.val + 2) (by omega), hmatch (j.val + 1) (by omega), hmatch j.val (by omega), hj]
    dsimp only [c]
    simp only [j.isLt, ↓reduceDIte]
  · exact absurd j.isLt (by omega)

/-- `vFromQ` is a left inverse to `qFromV` for any nonzero `t : RatFunc k`. -/
@[simp, grind =]
theorem vFromQ_qFromV {t : RatFunc k} (ht : t ≠ 0) (v : Fin (r - 1) → RatFunc k) :
    vFromQ t (qFromV t v) = v := by
  ext j
  by_cases hr : 2 ≤ r
  · let w : ℕ → RatFunc k := fun m ↦
      if h : 2 ≤ m ∧ m ≤ r then t ^ (r + 2) * v ⟨m - 2, by omega⟩ else 0
    have hw0 : w 0 = 0 := by simp [w]
    have hw1 : w 1 = 0 := by simp [w]
    have hconv := conv_second_diff t⁻¹ w hw0 hw1 j.val
    have hwj : w (j.val + 2) = t ^ (r + 2) * v j := by
      have h1 : 2 ≤ j.val + 2 ∧ j.val + 2 ≤ r := by omega
      simp only [w, h1]
      rfl
    have hmul : t ^ (r + 2) * vFromQ t (qFromV t v) j = t ^ (r + 2) * v j := by
      rw [← hwj, ← hconv]
      dsimp only [vFromQ]
      rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (j.val + 1)) (fun a ↦
        ((j.val - a + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (j.val - a) *
          (w (a + 2) - 2 * t⁻¹ * w (a + 1) + t⁻¹ ^ 2 * w a))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha_le : a.1 ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)
      have ha_lt : a.1 < r - 1 := by omega
      have hq : qFromV t v ⟨a.1, ha_lt⟩ = w (a.1 + 2) - 2 * t⁻¹ * w (a.1 + 1) + t⁻¹ ^ 2 * w a.1 :=
        rfl
      rw [hq, show j.val - a.1 + r + 2 = (j.val - a.1) + (r + 2) by omega, pow_add, inv_pow]
      have hc : t ^ (r + 2) * (t ^ (r + 2))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero (r + 2) ht)
      linear_combination ((j.val - a.1 + 1 : ℕ) : RatFunc k) * t⁻¹ ^ (j.val - a.1) *
        (w (a.1 + 2) - 2 * t⁻¹ * w (a.1 + 1) + t⁻¹ ^ 2 * w a.1) * hc
    exact mul_left_cancel₀ (pow_ne_zero (r + 2) ht) hmul
  · exact absurd j.isLt (by omega)

/-- Binomial expansion modulo `I^2`: for `y ∈ I`,
`(x + y)^(n + 1) - (x^(n + 1) + (n + 1) * x^n * y) ∈ I^2`. -/
private theorem add_pow_sub_linear_mem_sq {A : Type*} [CommRing A] (I : Ideal A) (x : A)
    {y : A} (hy : y ∈ I) :
    ∀ n : ℕ, (x + y) ^ (n + 1) - (x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * y) ∈ I ^ 2 := by
  intro n
  induction n with
  | zero =>
    have h0 : (x + y) ^ 1 - (x ^ 1 + ((1 : ℕ) : A) * x ^ 0 * y) = 0 := by simp
    rw [h0]; exact Ideal.zero_mem _
  | succ n ih =>
    have heq : (x + y) ^ (n + 2) - (x ^ (n + 2) + ((n + 2 : ℕ) : A) * x ^ (n + 1) * y) =
        (x + y) * ((x + y) ^ (n + 1) - (x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * y)) +
          ((n + 1 : ℕ) : A) * x ^ n * (y * y) := by
      push_cast; ring
    rw [heq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) ?_
    rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hy hy)

/-- Explicit formula for `compLocalGen0` in terms of `compLin` ratios on `D(compLin C α row0 0)`. -/
theorem compLocalGen0_eq (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (j : Fin (r - 1)) :
    compLocalGen0 hr C α row0 j =
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (compLin C α row0 0))
          (compLin C α row0 (⟨j.val + 1, by omega⟩ : Fin r).succ) *
        IsLocalization.Away.invSelf (compLin C α row0 0) -
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (compLin C α row0 0))
          (compLin C α row0 (⟨0, by omega⟩ : Fin r).succ) *
        IsLocalization.Away.invSelf (compLin C α row0 0)) ^ (j.val + 2) := by
  let e := veroneseChartEquiv (C.comp α) (C.comp_det_ne_zero α) row0 0
  have hx : ∀ i : Fin r,
      e.symm (algebraMap (MvPolynomial (Fin r) k) _ (MvPolynomial.X i)) =
        algebraMap (MvPolynomial (Fin r) k) _ (linForm (C.comp α) row0 i.succ) *
          IsLocalization.Away.invSelf (linForm (C.comp α) row0 0) := fun i ↦ by
    have h := veroneseChartEquiv_symm_X (C.comp α) (C.comp_det_ne_zero α) row0 0 i
    have h0 : (0 : Fin (r + 1)).succAbove i = i.succ := Fin.ext (by simp)
    rw [h0] at h
    exact h
  have hreg : veroneseRegSeq (k := k) hr j =
      MvPolynomial.X ⟨j.val + 1, by omega⟩ - MvPolynomial.X ⟨0, by omega⟩ ^ (j.val + 2) := rfl
  have hgen : e.symm (algebraMap (MvPolynomial (Fin r) k) _ (veroneseRegSeq hr j)) =
      algebraMap (MvPolynomial (Fin r) k) _
          (linForm (C.comp α) row0 (⟨j.val + 1, by omega⟩ : Fin r).succ) *
        IsLocalization.Away.invSelf (linForm (C.comp α) row0 0) -
      (algebraMap (MvPolynomial (Fin r) k) _
          (linForm (C.comp α) row0 (⟨0, by omega⟩ : Fin r).succ) *
        IsLocalization.Away.invSelf (linForm (C.comp α) row0 0)) ^ (j.val + 2) := by
    rw [hreg, map_sub, map_pow, map_sub, map_pow, hx, hx]
  exact hgen

/-- Explicit formula for `compLocalGenLast` in terms of `compLin` ratios on
`D(compLin C α row0 (Fin.last r))`. -/
theorem compLocalGenLast_eq (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (j : Fin (r - 1)) :
    compLocalGenLast hr C α row0 j =
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (compLin C α row0 (Fin.last r)))
          (compLin C α row0 (⟨r - 2 - j.val, by omega⟩ : Fin r).castSucc) *
        IsLocalization.Away.invSelf (compLin C α row0 (Fin.last r)) -
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (compLin C α row0 (Fin.last r)))
          (compLin C α row0 (⟨r - 1, by omega⟩ : Fin r).castSucc) *
        IsLocalization.Away.invSelf (compLin C α row0 (Fin.last r))) ^ (j.val + 2) := by
  let e := veroneseChartEquiv (C.comp α) (C.comp_det_ne_zero α) row0 (Fin.last r)
  have hx : ∀ i : Fin r,
      e.symm (algebraMap (MvPolynomial (Fin r) k) _ (MvPolynomial.X i)) =
        algebraMap (MvPolynomial (Fin r) k) _ (linForm (C.comp α) row0 i.castSucc) *
          IsLocalization.Away.invSelf (linForm (C.comp α) row0 (Fin.last r)) := fun i ↦ by
    have h := veroneseChartEquiv_symm_X (C.comp α) (C.comp_det_ne_zero α) row0 (Fin.last r) i
    have hlast : (Fin.last r).succAbove i = i.castSucc := Fin.ext (by simp [Fin.succAbove_last])
    rw [hlast] at h
    exact h
  have hreg : veroneseRegSeqRev (k := k) hr j = MvPolynomial.rename Fin.rev
      (MvPolynomial.X ⟨j.val + 1, by omega⟩ - MvPolynomial.X ⟨0, by omega⟩ ^ (j.val + 2)) := rfl
  have hgen : e.symm (algebraMap (MvPolynomial (Fin r) k) _ (veroneseRegSeqRev hr j)) =
      algebraMap (MvPolynomial (Fin r) k) _
          (linForm (C.comp α) row0 (⟨r - 2 - j.val, by omega⟩ : Fin r).castSucc) *
        IsLocalization.Away.invSelf (linForm (C.comp α) row0 (Fin.last r)) -
      (algebraMap (MvPolynomial (Fin r) k) _
          (linForm (C.comp α) row0 (⟨r - 1, by omega⟩ : Fin r).castSucc) *
        IsLocalization.Away.invSelf (linForm (C.comp α) row0 (Fin.last r))) ^ (j.val + 2) := by
    rw [hreg, map_sub, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X,
      map_sub, map_pow, map_sub, map_pow, hx, hx]
    have h1 : Fin.rev (⟨j.val + 1, by omega⟩ : Fin r) = ⟨r - 2 - j.val, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have h2 : Fin.rev (⟨0, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    rw [h1, h2]
  exact hgen

/-- **Veronese 3-term normal-bundle transition identity**: on any `k`-algebra `T` equipped with
`evT : T →ₐ[k] RatFunc k` extending `evChartComp C α row0` and inverting both `L₀` and `L_r`,
any `T`-linear map `φ : I_T →ₗ[T] RatFunc k` (where `T` acts on `RatFunc k` via `evT`) gives
identical `𝒪(r + 2)` normal coordinates `qFromU` and `qFromV` on `compLocalGen0` and
`compLocalGenLast`. -/
theorem qFromV_eq_qFromU_of_linearMap (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (T : Type*) [CommRing T] [Algebra k T]
    (π0 : Localization.Away (compLin C α row0 0) →ₐ[k] T)
    (πr : Localization.Away (compLin C α row0 (Fin.last r)) →ₐ[k] T)
    (hcompat : ∀ p : MvPolynomial (Fin r) k,
      π0 (algebraMap _ _ p) = πr (algebraMap _ _ p))
    (evT : T →ₐ[k] RatFunc k)
    (hev0 : ∀ p : MvPolynomial (Fin r) k, evT (π0 (algebraMap _ _ p)) = evChartComp C α row0 p)
    (I_T : Ideal T)
    (hI0 : ∀ j : Fin (r - 1), π0 (compLocalGen0 hr C α row0 j) ∈ I_T)
    (hIr : ∀ j : Fin (r - 1), πr (compLocalGenLast hr C α row0 j) ∈ I_T)
    (hIker : ∀ x ∈ I_T, evT x = 0)
    (φ : I_T →+ RatFunc k)
    (hφ_smul : ∀ (c : T) (x : I_T), φ (c • x) = evT c * φ x) :
    let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
    qFromV t (fun j ↦ φ ⟨πr (compLocalGenLast hr C α row0 j), hIr j⟩) =
      qFromU t (fun j ↦ φ ⟨π0 (compLocalGen0 hr C α row0 j), hI0 j⟩) := by
  let P := MvPolynomial (Fin r) k
  let L : Fin (r + 1) → P := fun m ↦ compLin C α row0 m
  let L0 := L 0
  let Lr := L (Fin.last r)
  let invL0 : T := π0 (IsLocalization.Away.invSelf L0)
  let invLr : T := πr (IsLocalization.Away.invSelf Lr)
  have hmul0 : π0 (algebraMap P _ L0) * invL0 = 1 := by
    dsimp only [invL0]; rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hmulr : πr (algebraMap P _ Lr) * invLr = 1 := by
    dsimp only [invLr]; rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  let z : Fin r → T := fun i ↦ π0 (algebraMap P _ (L i.succ)) * invL0
  let w : Fin r → T := fun i ↦ πr (algebraMap P _ (L i.castSucc)) * invLr
  let f : Fin (r - 1) → T := fun j ↦ π0 (compLocalGen0 hr C α row0 j)
  let g : Fin (r - 1) → T := fun j ↦ πr (compLocalGenLast hr C α row0 j)
  have hf_eq : ∀ j : Fin (r - 1), f j = z ⟨j.val + 1, by omega⟩ - z ⟨0, by omega⟩ ^ (j.val + 2) :=
    fun j ↦ by
      dsimp only [f]
      rw [compLocalGen0_eq, map_sub, map_pow, map_mul, map_mul]
  have hg_eq : ∀ j : Fin (r - 1),
      g j = w ⟨r - 2 - j.val, by omega⟩ - w ⟨r - 1, by omega⟩ ^ (j.val + 2) := fun j ↦ by
    dsimp only [g]
    rw [compLocalGenLast_eq, map_sub, map_pow, map_mul, map_mul]
  let fPad : ℕ → T := fun m ↦ if h : 2 ≤ m ∧ m ≤ r then f ⟨m - 2, by omega⟩ else 0
  have hfPad_mem : ∀ m : ℕ, fPad m ∈ I_T := fun m ↦ by
    dsimp only [fPad]; split_ifs with h
    · exact hI0 ⟨m - 2, by omega⟩
    · exact Ideal.zero_mem _
  have hL_ratio : ∀ m : Fin (r + 1),
      π0 (algebraMap P _ (L m)) * invL0 = z ⟨0, by omega⟩ ^ m.val + fPad m.val := fun m ↦ by
    by_cases hm0 : m.val = 0
    · have hm : m = 0 := Fin.ext hm0
      subst hm; simp [fPad, hmul0, L0]
    · by_cases hm1 : m.val = 1
      · have h0r : 0 < r := by omega
        have hm : m = (⟨0, h0r⟩ : Fin r).succ := Fin.ext (by simp [hm1])
        rw [hm]; simp [fPad, z]
      · have hge2 : 2 ≤ m.val ∧ m.val ≤ r := ⟨by omega, Nat.le_of_lt_succ m.isLt⟩
        have hm : m = (⟨m.val - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
        have hL_eq : π0 (algebraMap P _ (L m)) * invL0 = z ⟨m.val - 1, by omega⟩ := by
          dsimp only [z]; rw [← hm]
        have hf' := hf_eq ⟨m.val - 2, by omega⟩
        simp only [fPad, hge2, and_self, ↓reduceDIte]
        rw [hL_eq, hf']
        have hidx : (⟨m.val - 2 + 1, by omega⟩ : Fin r) = ⟨m.val - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hexp : m.val - 2 + 2 = m.val := by omega
        rw [hidx, hexp]
        ring
  have hz_last_mul_w : ∀ i : Fin r, z ⟨r - 1, by omega⟩ * w i =
      π0 (algebraMap P _ (L i.castSucc)) * invL0 := fun i ↦ by
    have hlast : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := Fin.ext (by simp; omega)
    dsimp only [z, w]
    rw [hlast, hcompat (L (Fin.last r)), hcompat (L i.castSucc)]
    calc (πr (algebraMap P _ (L (Fin.last r))) * invL0) *
            (πr (algebraMap P _ (L i.castSucc)) * invLr)
        = (πr (algebraMap P _ Lr) * invLr) * (πr (algebraMap P _ (L i.castSucc)) * invL0) := by
          dsimp only [Lr]; ring
      _ = πr (algebraMap P _ (L i.castSucc)) * invL0 := by rw [hmulr, one_mul]
  have hφ_sq : ∀ x ∈ I_T ^ 2, ∀ hx : x ∈ I_T, φ ⟨x, hx⟩ = 0 := by
    have hmain : ∀ x ∈ I_T * I_T, ∃ hx : x ∈ I_T, φ ⟨x, hx⟩ = 0 := fun x hx2 ↦ by
      refine Submodule.mul_induction_on hx2 (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
      · refine ⟨Ideal.mul_mem_left I_T a hb, ?_⟩
        have harg : (⟨a * b, Ideal.mul_mem_left I_T a hb⟩ : I_T) = a • ⟨b, hb⟩ := Subtype.ext rfl
        rw [harg, hφ_smul, hIker a ha, zero_mul]
      · obtain ⟨haI, ha0⟩ := ha
        obtain ⟨hbI, hb0⟩ := hb
        refine ⟨Ideal.add_mem I_T haI hbI, ?_⟩
        have harg : (⟨a + b, Ideal.add_mem I_T haI hbI⟩ : I_T) = ⟨a, haI⟩ + ⟨b, hbI⟩ := rfl
        rw [harg, map_add, ha0, hb0, add_zero]
    intro x hx2 hx
    rw [sq] at hx2
    obtain ⟨_, h0⟩ := hmain x hx2
    exact h0
  let z0 : T := z ⟨0, by omega⟩
  let zlast : T := z ⟨r - 1, by omega⟩
  have hrel_sq : ∀ j : Fin (r - 1),
      zlast ^ (j.val + 2) * g j -
        (z0 ^ (r * (j.val + 1)) * fPad (r - 2 - j.val) +
          ((j.val + 1 : ℕ) : T) * z0 ^ (r * j.val + (r - 2 - j.val)) * fPad r -
          ((j.val + 2 : ℕ) : T) * z0 ^ ((r - 1) * (j.val + 1)) * fPad (r - 1)) ∈ I_T ^ 2 := by
    intro j
    have hgj : zlast ^ (j.val + 2) * g j =
        zlast ^ (j.val + 1) * (z0 ^ (r - 2 - j.val) + fPad (r - 2 - j.val)) -
          (z0 ^ (r - 1) + fPad (r - 1)) ^ (j.val + 2) := by
      rw [hg_eq j, mul_sub]
      congr 1
      · calc zlast ^ (j.val + 2) * w ⟨r - 2 - j.val, by omega⟩
            = zlast ^ (j.val + 1) * (zlast * w ⟨r - 2 - j.val, by omega⟩) := by
              rw [pow_succ]; ring
          _ = zlast ^ (j.val + 1) *
                (π0 (algebraMap P _ (L (⟨r - 2 - j.val, by omega⟩ : Fin r).castSucc)) * invL0) := by
              rw [hz_last_mul_w]
          _ = zlast ^ (j.val + 1) * (z0 ^ (r - 2 - j.val) + fPad (r - 2 - j.val)) := by
              rw [hL_ratio]; rfl
      · rw [← mul_pow, hz_last_mul_w, hL_ratio]; rfl
    have hzlast_eq : zlast = z0 ^ r + fPad r := by
      have h := hL_ratio (Fin.last r)
      have hfin : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := Fin.ext (by simp; omega)
      dsimp only [zlast, z, z0]; rw [hfin]; exact h
    rw [hgj, hzlast_eq]
    have hbin1 := add_pow_sub_linear_mem_sq I_T (z0 ^ r) (hfPad_mem r) j.val
    have hbin2 := add_pow_sub_linear_mem_sq I_T (z0 ^ (r - 1)) (hfPad_mem (r - 1)) (j.val + 1)
    have hexp_eq : r * (j.val + 1) + (r - 2 - j.val) = (r - 1) * (j.val + 2) := by
      have h1 : j.val ≤ r - 2 := by omega
      have h2 : 1 ≤ r := by omega
      zify [hr, h1, h2]; ring
    have hpow_cancel : (z0 ^ r) ^ (j.val + 1) * z0 ^ (r - 2 - j.val) =
        (z0 ^ (r - 1)) ^ (j.val + 2) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, hexp_eq]
    have hpow_r : (z0 ^ r) ^ j.val * z0 ^ (r - 2 - j.val) = z0 ^ (r * j.val + (r - 2 - j.val)) := by
      rw [← pow_mul, ← pow_add]
    have hpow_r1 : (z0 ^ (r - 1)) ^ (j.val + 1) = z0 ^ ((r - 1) * (j.val + 1)) := by
      rw [← pow_mul]
    have hpow_j1 : (z0 ^ r) ^ (j.val + 1) = z0 ^ (r * (j.val + 1)) := by
      rw [← pow_mul]
    let d1 := (z0 ^ r + fPad r) ^ (j.val + 1) -
      ((z0 ^ r) ^ (j.val + 1) + ((j.val + 1 : ℕ) : T) * (z0 ^ r) ^ j.val * fPad r)
    let d2 := (z0 ^ (r - 1) + fPad (r - 1)) ^ (j.val + 2) -
      ((z0 ^ (r - 1)) ^ (j.val + 2) +
        ((j.val + 2 : ℕ) : T) * (z0 ^ (r - 1)) ^ (j.val + 1) * fPad (r - 1))
    have hdecomp :
        (z0 ^ r + fPad r) ^ (j.val + 1) * (z0 ^ (r - 2 - j.val) + fPad (r - 2 - j.val)) -
          (z0 ^ (r - 1) + fPad (r - 1)) ^ (j.val + 2) -
          (z0 ^ (r * (j.val + 1)) * fPad (r - 2 - j.val) +
            ((j.val + 1 : ℕ) : T) * z0 ^ (r * j.val + (r - 2 - j.val)) * fPad r -
            ((j.val + 2 : ℕ) : T) * z0 ^ ((r - 1) * (j.val + 1)) * fPad (r - 1)) =
        d1 * (z0 ^ (r - 2 - j.val) + fPad (r - 2 - j.val)) +
          ((j.val + 1 : ℕ) : T) * (z0 ^ r) ^ j.val * (fPad r * fPad (r - 2 - j.val)) - d2 := by
      dsimp only [d1, d2]
      rw [← hpow_j1, ← hpow_r, ← hpow_r1]
      linear_combination hpow_cancel
    rw [hdecomp]
    refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hbin1) ?_) hbin2
    rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hfPad_mem r) (hfPad_mem (r - 2 - j.val)))
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hev_z0 : evT z0 = t := by
    have hL0_ev : evT (π0 (algebraMap P _ L0)) =
        1 / algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
      rw [hev0 L0]; simpa [L0, L] using evChartComp_compLin C α row0 hrow 0
    have hL1_ev : evT (π0 (algebraMap P _ (L (⟨0, by omega⟩ : Fin r).succ))) =
        t / algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
      rw [hev0]
      have h1 := evChartComp_compLin C α row0 hrow (⟨0, by omega⟩ : Fin r).succ
      simpa [L, t] using h1
    have hD0 : algebraMap k[X] (RatFunc k) (compPoly C α row0) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hrow
    have hinv_ev : evT invL0 = algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
      have h1 := congrArg evT hmul0
      rw [map_mul, map_one, hL0_ev] at h1
      field_simp [hD0] at h1
      exact h1
    dsimp only [z0, z]
    rw [map_mul, hL1_ev, hinv_ev]
    field_simp [hD0]
  have hev_zlast : evT zlast = t ^ r := by
    have h := congrArg evT (hL_ratio (Fin.last r))
    have hfin : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := Fin.ext (by simp; omega)
    dsimp only [zlast, z]
    rw [hfin, h, Fin.val_last, map_add, map_pow, hev_z0, hIker _ (hfPad_mem r), add_zero]
  let uPad : ℕ → RatFunc k := fun m ↦ φ ⟨fPad m, hfPad_mem m⟩
  have hφ_g : ∀ j : Fin (r - 1),
      t ^ (r + 2) * φ ⟨g j, hIr j⟩ =
        t ^ 2 * uPad (r - 2 - j.val) +
          ((j.val + 1 : ℕ) : RatFunc k) * t⁻¹ ^ j.val * uPad r -
          ((j.val + 2 : ℕ) : RatFunc k) * t * t⁻¹ ^ j.val * uPad (r - 1) := by
    intro j
    let rhs : T := z0 ^ (r * (j.val + 1)) * fPad (r - 2 - j.val) +
      ((j.val + 1 : ℕ) : T) * z0 ^ (r * j.val + (r - 2 - j.val)) * fPad r -
      ((j.val + 2 : ℕ) : T) * z0 ^ ((r - 1) * (j.val + 1)) * fPad (r - 1)
    have hrhs_mem : rhs ∈ I_T :=
      Ideal.sub_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hfPad_mem _))
          (Ideal.mul_mem_left _ _ (hfPad_mem _)))
        (Ideal.mul_mem_left _ _ (hfPad_mem _))
    have hdiff_mem : zlast ^ (j.val + 2) * g j - rhs ∈ I_T :=
      Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hIr j)) hrhs_mem
    have h0 := hφ_sq _ (hrel_sq j) hdiff_mem
    have hsplit : (⟨zlast ^ (j.val + 2) * g j - rhs, hdiff_mem⟩ : I_T) =
        zlast ^ (j.val + 2) • ⟨g j, hIr j⟩ -
          (z0 ^ (r * (j.val + 1)) • ⟨fPad (r - 2 - j.val), hfPad_mem _⟩ +
            (((j.val + 1 : ℕ) : T) * z0 ^ (r * j.val + (r - 2 - j.val))) •
              ⟨fPad r, hfPad_mem _⟩ -
            (((j.val + 2 : ℕ) : T) * z0 ^ ((r - 1) * (j.val + 1))) •
              ⟨fPad (r - 1), hfPad_mem _⟩) := Subtype.ext (by dsimp only [rhs]; rfl)
    rw [hsplit, map_sub, map_sub, map_add, hφ_smul, hφ_smul, hφ_smul, hφ_smul] at h0
    simp only [map_pow, map_mul, map_natCast, hev_zlast, hev_z0, sub_eq_zero] at h0
    have hmul_eq : t ^ (r * (j.val + 2)) * φ ⟨g j, hIr j⟩ =
        t ^ (r * (j.val + 1)) * uPad (r - 2 - j.val) +
          ((j.val + 1 : ℕ) : RatFunc k) * t ^ (r * j.val + (r - 2 - j.val)) * uPad r -
          ((j.val + 2 : ℕ) : RatFunc k) * t ^ ((r - 1) * (j.val + 1)) * uPad (r - 1) := by
      simpa [← pow_mul, uPad] using h0
    have hinv_cancel : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n ↦ by
      rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    have hscale := congrArg (· * (t⁻¹ ^ (r * (j.val + 1) - 2))) hmul_eq
    have h2le : 2 ≤ r * (j.val + 1) := by nlinarith
    have h1le : 1 ≤ r := by omega
    have hjle : j.val ≤ r - 2 := by omega
    have he0 : r * (j.val + 2) = (r + 2) + (r * (j.val + 1) - 2) := by
      zify [h2le]; ring
    have he1 : r * (j.val + 1) = 2 + (r * (j.val + 1) - 2) := by
      zify [h2le]; ring
    have he2 : r * (j.val + 1) - 2 = (r * j.val + (r - 2 - j.val)) + j.val := by
      zify [hr, h2le, hjle]; ring
    have hL : t ^ (r * (j.val + 2)) * φ ⟨g j, hIr j⟩ * t⁻¹ ^ (r * (j.val + 1) - 2) =
        t ^ (r + 2) * φ ⟨g j, hIr j⟩ := by
      rw [he0, pow_add]
      calc t ^ (r + 2) * t ^ (r * (j.val + 1) - 2) * φ ⟨g j, hIr j⟩ *
              t⁻¹ ^ (r * (j.val + 1) - 2)
          = t ^ (r + 2) * φ ⟨g j, hIr j⟩ *
              (t ^ (r * (j.val + 1) - 2) * t⁻¹ ^ (r * (j.val + 1) - 2)) := by ring
        _ = t ^ (r + 2) * φ ⟨g j, hIr j⟩ := by rw [hinv_cancel, mul_one]
    have hR1 : t ^ (r * (j.val + 1)) * t⁻¹ ^ (r * (j.val + 1) - 2) = t ^ 2 := by
      rw [show t ^ (r * (j.val + 1)) = t ^ 2 * t ^ (r * (j.val + 1) - 2) by rw [← pow_add, ← he1],
        mul_assoc, hinv_cancel, mul_one]
    have hR2 : t ^ (r * j.val + (r - 2 - j.val)) * t⁻¹ ^ (r * (j.val + 1) - 2) =
        t⁻¹ ^ j.val := by
      rw [he2, pow_add t⁻¹ (r * j.val + (r - 2 - j.val)) j.val, ← mul_assoc, hinv_cancel, one_mul]
    have hR3 : t ^ ((r - 1) * (j.val + 1)) * t⁻¹ ^ (r * (j.val + 1) - 2) =
        t * t⁻¹ ^ j.val := by
      have he3' : (r - 1) * (j.val + 1) + j.val = (r * (j.val + 1) - 2) + 1 := by
        zify [h1le, h2le]; ring
      apply mul_right_cancel₀ (pow_ne_zero (r * (j.val + 1) - 2) ht0)
      calc t ^ ((r - 1) * (j.val + 1)) * t⁻¹ ^ (r * (j.val + 1) - 2) *
              t ^ (r * (j.val + 1) - 2)
          = t ^ ((r - 1) * (j.val + 1)) *
              (t ^ (r * (j.val + 1) - 2) * t⁻¹ ^ (r * (j.val + 1) - 2)) := by ring
        _ = t ^ ((r - 1) * (j.val + 1)) := by rw [hinv_cancel, mul_one]
        _ = t ^ ((r - 1) * (j.val + 1)) * (t ^ j.val * t⁻¹ ^ j.val) := by
            rw [hinv_cancel, mul_one]
        _ = t ^ ((r - 1) * (j.val + 1) + j.val) * t⁻¹ ^ j.val := by rw [pow_add]; ring
        _ = t * t⁻¹ ^ j.val * t ^ (r * (j.val + 1) - 2) := by
            rw [he3', pow_succ]; ring
    rw [hL, sub_mul, add_mul] at hscale
    rw [hscale]
    calc t ^ (r * (j.val + 1)) * uPad (r - 2 - j.val) * t⁻¹ ^ (r * (j.val + 1) - 2) +
            ((j.val + 1 : ℕ) : RatFunc k) * t ^ (r * j.val + (r - 2 - j.val)) * uPad r *
              t⁻¹ ^ (r * (j.val + 1) - 2) -
            ((j.val + 2 : ℕ) : RatFunc k) * t ^ ((r - 1) * (j.val + 1)) * uPad (r - 1) *
              t⁻¹ ^ (r * (j.val + 1) - 2)
        = (t ^ (r * (j.val + 1)) * t⁻¹ ^ (r * (j.val + 1) - 2)) * uPad (r - 2 - j.val) +
            ((j.val + 1 : ℕ) : RatFunc k) *
              (t ^ (r * j.val + (r - 2 - j.val)) * t⁻¹ ^ (r * (j.val + 1) - 2)) * uPad r -
            ((j.val + 2 : ℕ) : RatFunc k) *
              (t ^ ((r - 1) * (j.val + 1)) * t⁻¹ ^ (r * (j.val + 1) - 2)) * uPad (r - 1) := by
          ring
      _ = t ^ 2 * uPad (r - 2 - j.val) +
            ((j.val + 1 : ℕ) : RatFunc k) * t⁻¹ ^ j.val * uPad r -
            ((j.val + 2 : ℕ) : RatFunc k) * t * t⁻¹ ^ j.val * uPad (r - 1) := by
          rw [hR1, hR2, hR3]; ring
  have huPad_match : ∀ m : ℕ,
      (if h : 2 ≤ m ∧ m ≤ r then φ ⟨f ⟨m - 2, by omega⟩, hI0 ⟨m - 2, by omega⟩⟩ else 0) =
        uPad m := fun m ↦ by
    dsimp only [uPad, fPad]; split_ifs with h
    · rfl
    · exact map_zero φ |>.symm
  ext j
  dsimp only [qFromV, qFromU]
  rw [huPad_match (r - j.val), huPad_match (r - 1 - j.val), huPad_match (r - 2 - j.val)]
  rcases j with ⟨jv, hjv⟩
  cases jv with
  | zero =>
    have h2 : 2 ≤ 0 + 2 ∧ 0 + 2 ≤ r := by omega
    have h1 : ¬ (2 ≤ 0 + 1 ∧ 0 + 1 ≤ r) := by omega
    have h0 : ¬ (2 ≤ 0 ∧ 0 ≤ r) := by omega
    simp only [h2, h1, h0, and_self, ↓reduceDIte, mul_zero, sub_zero, add_zero, Nat.sub_zero]
    change t ^ (r + 2) * φ ⟨g ⟨0, by omega⟩, hIr ⟨0, by omega⟩⟩ = _
    rw [hφ_g ⟨0, by omega⟩]
    simp only [Nat.sub_zero, zero_add, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.cast_ofNat]
    ring
  | succ jv =>
    cases jv with
    | zero =>
      have h3 : 2 ≤ 1 + 2 ∧ 1 + 2 ≤ r := by omega
      have h2 : 2 ≤ 1 + 1 ∧ 1 + 1 ≤ r := by omega
      have h1 : ¬ (2 ≤ 1 ∧ 1 ≤ r) := by omega
      simp only [h3, h2, h1, and_self, ↓reduceDIte, mul_zero, add_zero]
      change t ^ (r + 2) * φ ⟨g ⟨1, by omega⟩, hIr ⟨1, by omega⟩⟩ -
          2 * t⁻¹ * (t ^ (r + 2) * φ ⟨g ⟨0, by omega⟩, hIr ⟨0, by omega⟩⟩) = _
      rw [hφ_g ⟨1, by omega⟩, hφ_g ⟨0, by omega⟩]
      have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
      have hti' : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
      have e1 : r - 1 - 1 = r - 2 := by omega
      have e2 : r - 2 - 1 = r - 3 := by omega
      rw [e1, e2]
      push_cast
      calc t ^ 2 * uPad (r - 3) + 2 * t⁻¹ ^ 1 * uPad r - 3 * t * t⁻¹ ^ 1 * uPad (r - 1) -
              2 * t⁻¹ * (t ^ 2 * uPad (r - 2) + 1 * t⁻¹ ^ 0 * uPad r -
                2 * t * t⁻¹ ^ 0 * uPad (r - 1))
          = (4 * (t⁻¹ * t) - 3 * (t * t⁻¹)) * uPad (r - 1) -
              2 * (t⁻¹ * t) * t * uPad (r - 2) + t ^ 2 * uPad (r - 3) := by ring
        _ = uPad (r - 1) - 2 * t * uPad (r - 2) + t ^ 2 * uPad (r - 3) := by
            rw [hti, hti']; ring
    | succ jv =>
      have h4 : 2 ≤ jv + 2 + 2 ∧ jv + 2 + 2 ≤ r := by omega
      have h3 : 2 ≤ jv + 2 + 1 ∧ jv + 2 + 1 ≤ r := by omega
      have h2 : 2 ≤ jv + 2 ∧ jv + 2 ≤ r := by omega
      simp only [h4, h3, h2, and_self, ↓reduceDIte]
      have s2 : jv + 2 + 2 - 2 = jv + 2 := by omega
      have s1 : jv + 2 + 1 - 2 = jv + 1 := by omega
      have s0 : jv + 2 - 2 = jv := by omega
      have hφ2 := hφ_g ⟨jv + 2, by omega⟩
      have hφ1 := hφ_g ⟨jv + 1, by omega⟩
      have hφ0 := hφ_g ⟨jv, by omega⟩
      simp only [s2, s1, s0]
      change t ^ (r + 2) * φ ⟨g ⟨jv + 2, by omega⟩, hIr ⟨jv + 2, by omega⟩⟩ -
          2 * t⁻¹ * (t ^ (r + 2) * φ ⟨g ⟨jv + 1, by omega⟩, hIr ⟨jv + 1, by omega⟩⟩) +
          t⁻¹ ^ 2 * (t ^ (r + 2) * φ ⟨g ⟨jv, by omega⟩, hIr ⟨jv, by omega⟩⟩) = _
      rw [hφ2, hφ1, hφ0]
      have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
      have hti' : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
      have e1 : r - 2 - (jv + 1) = r - 1 - (jv + 2) := by omega
      have e0 : r - 2 - jv = r - (jv + 2) := by omega
      rw [e1, e0]
      push_cast
      rw [pow_succ t⁻¹ (jv + 1), pow_succ t⁻¹ jv]
      have hti2 : t⁻¹ ^ 2 * t ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
      calc t ^ 2 * uPad (r - 2 - (jv + 2)) +
              (↑jv + 2 + 1) * (t⁻¹ ^ jv * t⁻¹ * t⁻¹) * uPad r -
              (↑jv + 2 + 2) * t * (t⁻¹ ^ jv * t⁻¹ * t⁻¹) * uPad (r - 1) -
              2 * t⁻¹ * (t ^ 2 * uPad (r - 1 - (jv + 2)) +
                (↑jv + 1 + 1) * (t⁻¹ ^ jv * t⁻¹) * uPad r -
                (↑jv + 1 + 2) * t * (t⁻¹ ^ jv * t⁻¹) * uPad (r - 1)) +
              t⁻¹ ^ 2 * (t ^ 2 * uPad (r - (jv + 2)) +
                (↑jv + 1) * t⁻¹ ^ jv * uPad r -
                (↑jv + 2) * t * t⁻¹ ^ jv * uPad (r - 1))
          = (t⁻¹ ^ 2 * t ^ 2) * uPad (r - (jv + 2)) -
              2 * (t⁻¹ * t) * t * uPad (r - 1 - (jv + 2)) +
              t ^ 2 * uPad (r - 2 - (jv + 2)) := by ring
        _ = uPad (r - (jv + 2)) - 2 * t * uPad (r - 1 - (jv + 2)) +
              t ^ 2 * uPad (r - 2 - (jv + 2)) := by rw [hti2, hti']; ring

/-- `chartGlueEquiv` carries `homCoord r 0 l` to `homCoord r (Fin.last r) l * Y₀⁻¹`. -/
theorem chartGlueEquiv_homCoord (hr : 1 ≤ r) (l : Fin (r + 1)) :
    chartGlueEquiv k hr
        (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k))
          (homCoord r 0 l)) =
      algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k))
        (homCoord r (Fin.last r) l) *
      IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k) := by
  let yZero : MvPolynomial (Fin r) k := MvPolynomial.X (chart1Zero hr)
  refine Fin.cases ?_ (fun i ↦ ?_) l
  · rw [homCoord_self, map_one, map_one]
    have hc1 : (chart1Zero hr).val = 0 := rfl
    have h0 : (0 : Fin (r + 1)) = (Fin.last r).succAbove (chart1Zero hr) :=
      Fin.ext (by rw [Fin.succAbove_last]; exact hc1.symm)
    rw [h0, homCoord_succAbove]
    exact (IsLocalization.Away.mul_invSelf yZero).symm
  · have hsucc : i.succ = (0 : Fin (r + 1)).succAbove i :=
      Fin.ext (by simp)
    rw [hsucc, homCoord_succAbove, chartGlueEquiv_X]
    by_cases hlt : i.val + 1 < r
    · simp only [hlt, ↓reduceDIte]
      have hcast : i.succ = (Fin.last r).succAbove ⟨i.val + 1, hlt⟩ :=
        Fin.ext (by simp [Fin.succAbove_last])
      rw [← hsucc, hcast, homCoord_succAbove]
    · simp only [hlt, ↓reduceDIte]
      have hlast : i.succ = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
      rw [← hsucc, hlast, homCoord_self, map_one, one_mul]

/-- `chartGlueEquiv` carries `compLin C α 0 m` to `compLin C α (Fin.last r) m * Y₀⁻¹`. -/
theorem chartGlueEquiv_compLin (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (m : Fin (r + 1)) :
    chartGlueEquiv k hr
        (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k))
          (compLin C α 0 m)) =
      algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k))
        (compLin C α (Fin.last r) m) *
      IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k) := by
  have hC : ∀ c : k, chartGlueEquiv k hr
        (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart0Last hr) : MvPolynomial (Fin r) k))
          (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (MvPolynomial.X (chart1Zero hr) : MvPolynomial (Fin r) k))
        (MvPolynomial.C c) := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  rw [compLin_def, compLin_def, linForm_def, linForm_def]
  simp only [map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hC, chartGlueEquiv_homCoord hr l, mul_assoc]

/-- Under `chartGlueEquiv`, the local generators `compLocalGen0 hr C α 0` on `U₀` map identically
(with scaling factor `1`) to `compLocalGen0 hr C α (Fin.last r)` on `U₁`. -/
theorem compLocalGen0_chartGlue_compat (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (T : Type*) [CommRing T] [Algebra k T]
    (π0 : Localization.Away (compLin C α 0 0) →ₐ[k] T)
    (π1 : Localization.Away (compLin C α (Fin.last r) 0) →ₐ[k] T)
    (ι0 : Localization.Away (MvPolynomial.X (chart0Last (by omega : 1 ≤ r)) :
      MvPolynomial (Fin r) k) →ₐ[k] T)
    (ι1 : Localization.Away (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) :
      MvPolynomial (Fin r) k) →ₐ[k] T)
    (hcomp : ι1.comp (chartGlueEquiv k (by omega : 1 ≤ r)).toAlgHom = ι0)
    (hπ0 : ∀ q : MvPolynomial (Fin r) k,
      π0 (algebraMap (MvPolynomial (Fin r) k) _ q) = ι0 (algebraMap (MvPolynomial (Fin r) k) _ q))
    (hπ1 : ∀ q : MvPolynomial (Fin r) k,
      π1 (algebraMap (MvPolynomial (Fin r) k) _ q) = ι1 (algebraMap (MvPolynomial (Fin r) k) _ q))
    (j : Fin (r - 1)) :
    π0 (compLocalGen0 hr C α 0 j) = π1 (compLocalGen0 hr C α (Fin.last r) j) := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let invY0 : T :=
    ι1 (IsLocalization.Away.invSelf (MvPolynomial.X (chart1Zero hr1) : P))
  have hlin : ∀ m : Fin (r + 1),
      π0 (algebraMap P _ (compLin C α 0 m)) =
        π1 (algebraMap P _ (compLin C α (Fin.last r) m)) * invY0 := fun m ↦ by
    rw [hπ0, hπ1, ← AlgHom.congr_fun hcomp (algebraMap P _ (compLin C α 0 m))]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    dsimp only [P]
    rw [chartGlueEquiv_compLin hr1 C α m, map_mul]
  let invL0_0 : T := π0 (IsLocalization.Away.invSelf (compLin C α 0 0))
  let invL0_1 : T := π1 (IsLocalization.Away.invSelf (compLin C α (Fin.last r) 0))
  have hmul0 : π0 (algebraMap P _ (compLin C α 0 0)) * invL0_0 = 1 := by
    dsimp only [invL0_0]; rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hmul1 : π1 (algebraMap P _ (compLin C α (Fin.last r) 0)) * invL0_1 = 1 := by
    dsimp only [invL0_1]; rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hinv_rel : invY0 * invL0_0 = invL0_1 := by
    calc invY0 * invL0_0
        = (π1 (algebraMap P _ (compLin C α (Fin.last r) 0)) * invL0_1) * (invY0 * invL0_0) := by
          rw [hmul1, one_mul]
      _ = ((π1 (algebraMap P _ (compLin C α (Fin.last r) 0)) * invY0) * invL0_0) * invL0_1 := by
          ring
      _ = (π0 (algebraMap P _ (compLin C α 0 0)) * invL0_0) * invL0_1 := by rw [← hlin 0]
      _ = invL0_1 := by rw [hmul0, one_mul]
  have hratio : ∀ m : Fin (r + 1),
      π0 (algebraMap P _ (compLin C α 0 m)) * invL0_0 =
        π1 (algebraMap P _ (compLin C α (Fin.last r) m)) * invL0_1 := fun m ↦ by
    rw [hlin m, mul_assoc, hinv_rel]
  rw [compLocalGen0_eq, compLocalGen0_eq, map_sub, map_sub, map_pow, map_pow,
    map_mul, map_mul, map_mul, map_mul]
  change π0 (algebraMap P _ (compLin C α 0 _)) * invL0_0 -
      (π0 (algebraMap P _ (compLin C α 0 _)) * invL0_0) ^ (j.val + 2) =
    π1 (algebraMap P _ (compLin C α (Fin.last r) _)) * invL0_1 -
      (π1 (algebraMap P _ (compLin C α (Fin.last r) _)) * invL0_1) ^ (j.val + 2)
  rw [hratio, hratio]

end VeroneseTransition

end PaperLib.AlgebraicGeometry
