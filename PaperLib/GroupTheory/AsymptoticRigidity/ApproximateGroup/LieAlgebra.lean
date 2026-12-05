module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.OneParamNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trotter Product and Real Normed Space Structure on `OneParam G`

Constructs the Trotter sum `GleasonFrame.trotterAdd` on `Group.OneParam G` for any locally compact
Hausdorff group `G` with no small subgroups, proves the exact real vector space axioms and norm
triangle inequality, and establishes compactness of closed balls and finite dimensionality.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Trotter Product and Real Vector Space Structure on `OneParam G` -/

section TrotterAdd

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace GleasonFrame

/-- Telescoping bound comparing `(a * b) ^ M` with `a ^ M * b ^ M` via bilinear commutator
contraction. -/
theorem norm_mul_pow_mul_inv_pow_mul_pow_le (D : GleasonFrame G)
    {a b : G} {M : ℕ} (ha : ∀ j : ℕ, j ≤ M → a ^ j ∈ D.U₀)
    (hb : ∀ j : ℕ, j ≤ M → b ^ j ∈ D.U₀) :
    gleasonNorm D.U₀ ((a * b) ^ M * (a ^ M * b ^ M)⁻¹) ≤
      (M : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b := by
  let x : ℕ → G := fun j ↦ a ^ j * b ^ j * (a * b) ^ (M - j)
  have hstep : ∀ k : ℕ, k ≤ M →
      gleasonNorm D.U₀ (x 0 * (x k)⁻¹) ≤
        (k : ℝ) * (M : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b := by
    intro k hk
    induction k with
    | zero => simp [gleasonNorm_one]
    | succ k ih =>
      have hkM : k ≤ M := Nat.le_of_succ_le hk
      have hsub : M - k = (M - (k + 1)) + 1 := by omega
      have hlink : x k * (x (k + 1))⁻¹ = a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹ := by
        dsimp [x]
        rw [hsub, pow_succ', pow_succ, pow_succ]
        group
      have hmul : x 0 * (x (k + 1))⁻¹ = (x 0 * (x k)⁻¹) * (x k * (x (k + 1))⁻¹) := by group
      rw [hmul, Nat.cast_succ]
      have htri := gleasonNorm_mul_le D.U₀ (x 0 * (x k)⁻¹) (x k * (x (k + 1))⁻¹)
      have ha1 : a ∈ D.U₀ := by simpa using ha 1 (by omega)
      have hconj := D.conj_le (a ^ k) (ha k hkM) (b ^ k * a * (b ^ k)⁻¹ * a⁻¹)
      have hcomm := D.comm_le (b ^ k) (hb k hkM) a ha1
      have hbk := gleasonNorm_pow_le D.U₀ b k
      have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
      have hlink_bd : gleasonNorm D.U₀ (x k * (x (k + 1))⁻¹) ≤
          (M : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b := by
        rw [hlink]
        calc gleasonNorm D.U₀ (a ^ k * (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a ^ k)⁻¹)
            ≤ D.cConj * gleasonNorm D.U₀ (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) := hconj
          _ ≤ D.cConj * (D.cComm * gleasonNorm D.U₀ (b ^ k) * gleasonNorm D.U₀ a) :=
              mul_le_mul_of_nonneg_left hcomm (le_of_lt D.cConj_pos)
          _ ≤ D.cConj * (D.cComm * ((k : ℝ) * gleasonNorm D.U₀ b) * gleasonNorm D.U₀ a) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hbk (le_of_lt D.cComm_pos))
                  (gleasonNorm_nonneg D.U₀ a))
                (le_of_lt D.cConj_pos)
          _ = (k : ℝ) * (D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b) := by ring
          _ ≤ (M : ℝ) * (D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b) :=
              mul_le_mul_of_nonneg_right hk_le_M (by
                exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt D.cConj_pos)
                  (le_of_lt D.cComm_pos)) (gleasonNorm_nonneg D.U₀ a))
                  (gleasonNorm_nonneg D.U₀ b))
          _ = (M : ℝ) * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b := by ring
      have hih := ih hkM
      linarith
  have hM := hstep M le_rfl
  have hx0 : x 0 = (a * b) ^ M := by simp [x]
  have hxM : x M = a ^ M * b ^ M := by simp [x]
  rw [hx0, hxM] at hM
  simpa [sq] using hM

/-- Helper: convergence in `gleasonNorm` implies topological convergence in `G`. -/
theorem tendsto_of_tendsto_gleasonNorm [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    {ι : Type*} {l : Filter ι} {f : ι → G} {a : G}
    (hlim : Tendsto (fun i ↦ gleasonNorm D.U₀ (f i * a⁻¹)) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  have h1 : Tendsto (fun i ↦ f i * a⁻¹) l (𝓝 1) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro V hV
    obtain ⟨ε, hεpos, hε⟩ :=
      exists_gleasonNorm_lt_imp_mem D.isCompact_U₀ D.one_mem D.inv_U₀ D.nss1 D.δ_pos D.escape_sum hV
    have hev := (Metric.tendsto_nhds.mp hlim) ε hεpos
    refine hev.mono fun i hi ↦ hε _ ?_
    have : |gleasonNorm D.U₀ (f i * a⁻¹)| < ε := by simpa [Real.dist_eq] using hi
    rwa [abs_of_nonneg (gleasonNorm_nonneg D.U₀ _)] at this
  have hmul := h1.mul tendsto_const_nhds (b := a)
  rw [one_mul] at hmul
  exact hmul.congr fun i ↦ inv_mul_cancel_right (f i) a

/-- Helper: convergence of `α t * β t` approximations via Trotter products. -/
theorem exists_trotterAdd [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β : OneParam G) :
    ∃ γ : OneParam G,
      oneParamNorm D.U₀ γ ≤ oneParamNorm D.U₀ α + oneParamNorm D.U₀ β ∧
      ∀ t : ℝ, (oneParamNorm D.U₀ α + oneParamNorm D.U₀ β) * |t| ≤ D.δ / 2 →
        gleasonNorm D.U₀ (γ t * (α t * β t)⁻¹) ≤
          D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 := by
  let Mα : ℝ := oneParamNorm D.U₀ α
  let Mβ : ℝ := oneParamNorm D.U₀ β
  have hMα : 0 ≤ Mα := oneParamNorm_nonneg D.mem_nhds_U₀ α
  have hMβ : 0 ≤ Mβ := oneParamNorm_nonneg D.mem_nhds_U₀ β
  let M : ℝ := Mα + Mβ
  have hMnn : 0 ≤ M := add_nonneg hMα hMβ
  let T : ℕ → ℝ → G := fun n t ↦ (α (t / (n : ℝ)) * β (t / (n : ℝ))) ^ n
  let C : ℝ := D.cConj ^ 2 * D.cComm * Mα * Mβ
  have hCnn : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)) hMα) hMβ
  -- For `M * |t| ≤ D.δ / 2`, all partial powers of `T n t` lie in `D.U₀`.
  have hpow_mem : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → ∀ {n : ℕ}, 0 < n → ∀ j : ℕ, j ≤ n →
      (α (t / (n : ℝ)) * β (t / (n : ℝ))) ^ j ∈ D.U₀ ∧
      (α (t / (n : ℝ))) ^ j ∈ D.U₀ ∧
      (β (t / (n : ℝ))) ^ j ∈ D.U₀ := by
    intro t ht n hn j hj
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hjn : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hj)
    have hαj : gleasonNorm D.U₀ ((α (t / (n : ℝ))) ^ j) ≤ Mα * |t| := by
      calc gleasonNorm D.U₀ ((α (t / (n : ℝ))) ^ j)
          ≤ (j : ℝ) * gleasonNorm D.U₀ (α (t / (n : ℝ))) := gleasonNorm_pow_le D.U₀ _ j
        _ ≤ (j : ℝ) * (Mα * |t / (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α _)
              (Nat.cast_nonneg j)
        _ = ((j : ℝ) / (n : ℝ)) * (Mα * |t|) := by rw [abs_div, abs_of_pos hnR]; ring
        _ ≤ 1 * (Mα * |t|) :=
            mul_le_mul_of_nonneg_right hjn (mul_nonneg hMα (abs_nonneg t))
        _ = Mα * |t| := one_mul _
    have hβj : gleasonNorm D.U₀ ((β (t / (n : ℝ))) ^ j) ≤ Mβ * |t| := by
      calc gleasonNorm D.U₀ ((β (t / (n : ℝ))) ^ j)
          ≤ (j : ℝ) * gleasonNorm D.U₀ (β (t / (n : ℝ))) := gleasonNorm_pow_le D.U₀ _ j
        _ ≤ (j : ℝ) * (Mβ * |t / (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β _)
              (Nat.cast_nonneg j)
        _ = ((j : ℝ) / (n : ℝ)) * (Mβ * |t|) := by rw [abs_div, abs_of_pos hnR]; ring
        _ ≤ 1 * (Mβ * |t|) :=
            mul_le_mul_of_nonneg_right hjn (mul_nonneg hMβ (abs_nonneg t))
        _ = Mβ * |t| := one_mul _
    have hmulj : gleasonNorm D.U₀ ((α (t / (n : ℝ)) * β (t / (n : ℝ))) ^ j) ≤ M * |t| := by
      calc gleasonNorm D.U₀ ((α (t / (n : ℝ)) * β (t / (n : ℝ))) ^ j)
          ≤ (j : ℝ) * gleasonNorm D.U₀ (α (t / (n : ℝ)) * β (t / (n : ℝ))) :=
            gleasonNorm_pow_le D.U₀ _ j
        _ ≤ (j : ℝ) * (gleasonNorm D.U₀ (α (t / (n : ℝ))) +
              gleasonNorm D.U₀ (β (t / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (gleasonNorm_mul_le D.U₀ _ _) (Nat.cast_nonneg j)
        _ ≤ (j : ℝ) * (Mα * |t / (n : ℝ)| + Mβ * |t / (n : ℝ)|) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α _)
                (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β _)) (Nat.cast_nonneg j)
        _ = ((j : ℝ) / (n : ℝ)) * (M * |t|) := by
            rw [abs_div, abs_of_pos hnR]; dsimp [M]; ring
        _ ≤ 1 * (M * |t|) :=
            mul_le_mul_of_nonneg_right hjn (mul_nonneg hMnn (abs_nonneg t))
        _ = M * |t| := one_mul _
    refine ⟨D.mem_of_norm_lt (by linarith [D.δ_pos]),
      D.mem_of_norm_lt (by nlinarith [D.δ_pos, abs_nonneg t]),
      D.mem_of_norm_lt (by nlinarith [D.δ_pos, abs_nonneg t])⟩
  -- Key Cauchy refinement bound: comparing `T (N * K) t` with `T N t`.
  have hT_refine : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → ∀ {N K : ℕ}, 0 < N → 0 < K →
      gleasonNorm D.U₀ (T (N * K) t * (T N t)⁻¹) ≤ C * t ^ 2 / (N : ℝ) := by
    intro t ht N K hN hK
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hNKpos : 0 < N * K := Nat.mul_pos hN hK
    let a : G := α (t / ((N * K : ℕ) : ℝ))
    let b : G := β (t / ((N * K : ℕ) : ℝ))
    let u : G := (a * b) ^ K
    let v : G := a ^ K * b ^ K
    have huN : u ^ N = T (N * K) t := by
      dsimp [u, a, b, T]
      rw [← pow_mul, mul_comm K N]
    have hvN : v ^ N = T N t := by
      dsimp [v, a, b, T]
      have haK : α (t / ((N * K : ℕ) : ℝ)) ^ K = α (t / (N : ℝ)) := by
        rw [← α.map_nat_mul]
        congr 1; push_cast; field_simp [ne_of_gt hNpos, ne_of_gt hKpos]
      have hbK : β (t / ((N * K : ℕ) : ℝ)) ^ K = β (t / (N : ℝ)) := by
        rw [← β.map_nat_mul]
        congr 1; push_cast; field_simp [ne_of_gt hNpos, ne_of_gt hKpos]
      rw [haK, hbK]
    have hu_mem : ∀ j : ℕ, j < N → u ^ j ∈ D.U₀ := fun j hj ↦ by
      dsimp [u, a, b]
      rw [← pow_mul]
      have hle : K * j ≤ N * K := by rw [mul_comm K j]; exact Nat.mul_le_mul_right K (le_of_lt hj)
      exact (hpow_mem ht hNKpos (K * j) hle).1
    have ha_mem : ∀ j : ℕ, j ≤ K → a ^ j ∈ D.U₀ := fun j hj ↦
      (hpow_mem ht hNKpos j (le_trans hj (Nat.le_mul_of_pos_left K hN))).2.1
    have hb_mem : ∀ j : ℕ, j ≤ K → b ^ j ∈ D.U₀ := fun j hj ↦
      (hpow_mem ht hNKpos j (le_trans hj (Nat.le_mul_of_pos_left K hN))).2.2
    have h1 : gleasonNorm D.U₀ (u ^ N * (v ^ N)⁻¹) ≤
        (N : ℝ) * D.cConj * gleasonNorm D.U₀ (u * v⁻¹) :=
      D.norm_pow_mul_inv_pow_le hu_mem
    have h2 : gleasonNorm D.U₀ (u * v⁻¹) ≤
        (K : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b :=
      D.norm_mul_pow_mul_inv_pow_mul_pow_le ha_mem hb_mem
    have ha_bd : gleasonNorm D.U₀ a ≤ Mα * (|t| / ((N : ℝ) * (K : ℝ))) := by
      have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α (t / ((N * K : ℕ) : ℝ))
      have habs : |t / ((N * K : ℕ) : ℝ)| = |t| / ((N : ℝ) * (K : ℝ)) := by
        rw [abs_div, Nat.cast_mul, abs_of_pos (mul_pos hNpos hKpos)]
      rw [habs] at h
      exact h
    have hb_bd : gleasonNorm D.U₀ b ≤ Mβ * (|t| / ((N : ℝ) * (K : ℝ))) := by
      have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β (t / ((N * K : ℕ) : ℝ))
      have habs : |t / ((N * K : ℕ) : ℝ)| = |t| / ((N : ℝ) * (K : ℝ)) := by
        rw [abs_div, Nat.cast_mul, abs_of_pos (mul_pos hNpos hKpos)]
      rw [habs] at h
      exact h
    rw [← huN, ← hvN]
    calc gleasonNorm D.U₀ (u ^ N * (v ^ N)⁻¹)
        ≤ (N : ℝ) * D.cConj * gleasonNorm D.U₀ (u * v⁻¹) := h1
      _ ≤ (N : ℝ) * D.cConj *
            ((K : ℝ) ^ 2 * D.cConj * D.cComm * gleasonNorm D.U₀ a * gleasonNorm D.U₀ b) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hNpos) (le_of_lt D.cConj_pos))
      _ ≤ (N : ℝ) * D.cConj *
            ((K : ℝ) ^ 2 * D.cConj * D.cComm *
              (Mα * (|t| / ((N : ℝ) * (K : ℝ)))) *
              (Mβ * (|t| / ((N : ℝ) * (K : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt hNpos) (le_of_lt D.cConj_pos))
          have hc0 : 0 ≤ (K : ℝ) ^ 2 * D.cConj * D.cComm := by
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt D.cConj_pos))
              (le_of_lt D.cComm_pos)
          have hab := mul_le_mul ha_bd hb_bd (gleasonNorm_nonneg D.U₀ b)
            (mul_nonneg hMα (div_nonneg (abs_nonneg t) (le_of_lt (mul_pos hNpos hKpos))))
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hab hc0
      _ = C * t ^ 2 / (N : ℝ) := by
          dsimp [C]
          have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
          field_simp [ne_of_gt hNpos, ne_of_gt hKpos]
          nlinarith [hsq]
  -- Cauchy bound for arbitrary `N, K > 0`.
  have hT_cauchy : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → ∀ {N K : ℕ}, 0 < N → 0 < K →
      gleasonNorm D.U₀ (T K t * (T N t)⁻¹) ≤
        C * t ^ 2 * (1 / (N : ℝ) + 1 / (K : ℝ)) := by
    intro t ht N K hN hK
    have hid : T K t * (T N t)⁻¹ = (T (K * N) t * (T K t)⁻¹)⁻¹ * (T (N * K) t * (T N t)⁻¹) := by
      rw [mul_comm K N]; group
    rw [hid]
    have h1 := gleasonNorm_mul_le D.U₀ (T (K * N) t * (T K t)⁻¹)⁻¹ (T (N * K) t * (T N t)⁻¹)
    rw [gleasonNorm_inv D.inv_U₀] at h1
    have h2 := hT_refine ht hK hN
    have h3 := hT_refine ht hN hK
    have hsum : C * t ^ 2 / (K : ℝ) + C * t ^ 2 / (N : ℝ) =
        C * t ^ 2 * (1 / (N : ℝ) + 1 / (K : ℝ)) := by ring
    linarith
  -- Extract ultrafilter limit `L t` for every `t` with `M * |t| ≤ D.δ / 2`, and show `T n t → L t`.
  have hex_lim : ∀ t : ℝ, ∃ y : G, M * |t| ≤ D.δ / 2 →
      Tendsto (fun n : ℕ ↦ T (n + 1) t) (ultraFilter : Filter ℕ) (𝓝 y) := fun t ↦ by
    by_cases ht : M * |t| ≤ D.δ / 2
    · obtain ⟨y, -, hy⟩ := exists_tendsto_ultraFilter_of_isCompact D.isCompact_U₀
        (Filter.Eventually.of_forall fun n ↦ (hpow_mem ht (Nat.succ_pos n) (n + 1) le_rfl).1)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨1, fun h ↦ (ht h).elim⟩
  choose L hL_uf using hex_lim
  have hL_approx : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → ∀ {N : ℕ}, 0 < N →
      gleasonNorm D.U₀ (L t * (T N t)⁻¹) ≤ C * t ^ 2 / (N : ℝ) := by
    intro t ht N hN
    have hcont : Continuous (fun y : G ↦ gleasonNorm D.U₀ (y * (T N t)⁻¹)) :=
      (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).comp (continuous_id.mul continuous_const)
    have hlim_norm : Tendsto (fun n : ℕ ↦ gleasonNorm D.U₀ (T (n + 1) t * (T N t)⁻¹))
        (ultraFilter : Filter ℕ) (𝓝 (gleasonNorm D.U₀ (L t * (T N t)⁻¹))) :=
      hcont.continuousAt.tendsto.comp (hL_uf t ht)
    have hzero : Tendsto (fun n : ℕ ↦ C * t ^ 2 * (1 / (N : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)))
        (ultraFilter : Filter ℕ) (𝓝 (C * t ^ 2 * (1 / (N : ℝ) + 0))) := by
      have huf : (ultraFilter : Filter ℕ) ≤ atTop :=
        Nat.cofinite_eq_atTop ▸ Filter.hyperfilter_le_cofinite
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (h0.mono_left huf)))
    have hle := le_of_tendsto_of_tendsto hlim_norm hzero (Filter.Eventually.of_forall fun n ↦
      hT_cauchy ht hN (Nat.succ_pos n))
    simpa [add_zero, div_eq_mul_inv] using hle
  have hL_tendsto : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 →
      Tendsto (fun n : ℕ ↦ T (n + 1) t) atTop (𝓝 (L t)) := fun {t} ht ↦ by
    refine D.tendsto_of_tendsto_gleasonNorm ?_
    have h0 : Tendsto (fun n : ℕ ↦ C * t ^ 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * t ^ 2)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      simp [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    refine squeeze_zero (fun n ↦ gleasonNorm_nonneg D.U₀ _) (fun n ↦ ?_) h0
    have hsym : gleasonNorm D.U₀ (T (n + 1) t * (L t)⁻¹) =
        gleasonNorm D.U₀ (L t * (T (n + 1) t)⁻¹) := by
      rw [← gleasonNorm_inv D.inv_U₀ (L t * (T (n + 1) t)⁻¹), mul_inv_rev, inv_inv]
    rw [hsym]
    exact hL_approx ht (Nat.succ_pos n)
  -- `L (k * t) = (L t) ^ k` and `L (-t) = (L t)⁻¹` on the domain `M * |t| ≤ D.δ / 2`.
  have hL_nat_mul : ∀ {t : ℝ} {k : ℕ}, 0 < k → M * |(k : ℝ) * t| ≤ D.δ / 2 →
      L ((k : ℝ) * t) = (L t) ^ k := by
    intro t k hk hkt
    have ht : M * |t| ≤ D.δ / 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_mul, Nat.abs_cast] at hkt
      nlinarith [mul_nonneg hMnn (abs_nonneg t)]
    have hpow : Tendsto (fun n : ℕ ↦ (T (n + 1) t) ^ k) atTop (𝓝 ((L t) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto.comp (hL_tendsto ht)
    have hsub : Tendsto (fun n : ℕ ↦ T (k * (n + 1)) ((k : ℝ) * t)) atTop
        (𝓝 (L ((k : ℝ) * t))) := by
      have hmono : Tendsto (fun n : ℕ ↦ k * (n + 1) - 1) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun n hn ↦ ?_⟩
        have h1 : n + 1 ≤ k * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hk
        omega
      refine ((hL_tendsto hkt).comp hmono).congr fun n ↦ ?_
      simp only [Function.comp_apply]
      have hpos : 1 ≤ k * (n + 1) := Nat.mul_pos hk (Nat.succ_pos n)
      rw [Nat.sub_add_cancel hpos]
    have heq : (fun n : ℕ ↦ (T (n + 1) t) ^ k) = (fun n : ℕ ↦ T (k * (n + 1)) ((k : ℝ) * t)) := by
      ext n
      dsimp [T]
      rw [← pow_mul, mul_comm (n + 1) k]
      have hkR : (k : ℝ) ≠ 0 := by positivity
      have hdiv : (k : ℝ) * t / ((k * (n + 1) : ℕ) : ℝ) = t / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hkR]
      rw [hdiv]
    rw [heq] at hpow
    exact tendsto_nhds_unique hsub hpow
  have hL_zero : L 0 = 1 := by
    have h0 : M * |(0 : ℝ)| ≤ D.δ / 2 := by simp; linarith [D.δ_pos]
    have h := hL_tendsto h0
    have hconst : (fun n : ℕ ↦ T (n + 1) 0) = fun _ ↦ (1 : G) := by
      ext n; simp [T]
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hL_neg : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → L (-t) = (L t)⁻¹ := by
    intro t ht
    have hnt : M * |-t| ≤ D.δ / 2 := by simpa [abs_neg] using ht
    have hlim_inv : Tendsto (fun n : ℕ ↦ (T (n + 1) t)⁻¹) atTop (𝓝 ((L t)⁻¹)) :=
      continuous_inv.continuousAt.tendsto.comp (hL_tendsto ht)
    have hβ0 : Tendsto (fun n : ℕ ↦ β (-t / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ -t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-t)
        rw [mul_zero] at h
        refine h.congr fun n ↦ ?_; simp [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      simpa [Function.comp_def] using β.continuous.continuousAt.tendsto.comp h0
    have hconj_lim : Tendsto (fun n : ℕ ↦
        β (-t / ((n + 1 : ℕ) : ℝ)) * T (n + 1) (-t) * (β (-t / ((n + 1 : ℕ) : ℝ)))⁻¹)
        atTop (𝓝 (1 * L (-t) * 1⁻¹)) :=
      (hβ0.mul (hL_tendsto hnt)).mul (continuous_inv.continuousAt.tendsto.comp hβ0)
    simp only [one_mul, inv_one, mul_one] at hconj_lim
    have heq : ∀ n : ℕ, (T (n + 1) t)⁻¹ =
        β (-t / ((n + 1 : ℕ) : ℝ)) * T (n + 1) (-t) * (β (-t / ((n + 1 : ℕ) : ℝ)))⁻¹ := fun n ↦ by
      dsimp [T]
      have hdiv : -t / ((n + 1 : ℕ) : ℝ) = -(t / ((n + 1 : ℕ) : ℝ)) := neg_div _ _
      rw [hdiv, α.map_neg, β.map_neg, ← inv_pow, mul_inv_rev]
      let a : G := (α (t / ((n + 1 : ℕ) : ℝ)))⁻¹
      let b : G := (β (t / ((n + 1 : ℕ) : ℝ)))⁻¹
      change (b * a) ^ (n + 1) = b * (a * b) ^ (n + 1) * b⁻¹
      have hshift : ∀ m : ℕ, (b * a) ^ m * b = b * (a * b) ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ← mul_assoc, ih]; group
      rw [← hshift (n + 1)]; group
    exact tendsto_nhds_unique (hconj_lim.congr fun n ↦ (heq n).symm) hlim_inv
  have hL_int_mul : ∀ {t : ℝ} (p : ℤ), M * |(p : ℝ) * t| ≤ D.δ / 2 →
      L ((p : ℝ) * t) = (L t) ^ p := by
    intro t p hpt
    rcases Int.eq_nat_or_neg p with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hL_zero]
      · simpa [zpow_natCast] using hL_nat_mul hk (by simpa using hpt)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hL_zero]
      · have hpos : M * |(k : ℝ) * t| ≤ D.δ / 2 := by simpa [abs_mul, abs_neg] using hpt
        have h1 : L (-((k : ℝ) * t)) = (L ((k : ℝ) * t))⁻¹ := hL_neg hpos
        have h2 := hL_nat_mul hk hpos
        simpa [Int.cast_neg, Int.cast_natCast, neg_mul, zpow_neg, zpow_natCast, h2] using h1
  -- Continuity of `L` on `[-r₀, r₀]` where `r₀ = D.δ / (2 * (M + 1))`.
  let r₀ : ℝ := D.δ / (2 * (M + 1))
  have hr₀pos : 0 < r₀ := by positivity [D.δ_pos]
  have hr₀_dom : ∀ t : ℝ, |t| ≤ r₀ → M * |t| ≤ D.δ / 2 := fun t ht ↦ by
    have h1 : M * r₀ ≤ D.δ / 2 := by
      dsimp [r₀]
      have hMle : M ≤ M + 1 := by linarith
      have hpos : 0 < 2 * (M + 1) := by positivity
      calc M * (D.δ / (2 * (M + 1))) ≤ (M + 1) * (D.δ / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_right hMle (by positivity [D.δ_pos])
        _ = D.δ / 2 := by field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left ht hMnn) h1
  have hL_contOn : ∀ t₀ : ℝ, |t₀| < r₀ → ContinuousAt L t₀ := fun t₀ ht₀ ↦ by
    refine D.tendsto_of_tendsto_gleasonNorm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C * r₀ ^ 2 / ε)
    let m : ℕ := N + 1
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have htail : C * r₀ ^ 2 / (m : ℝ) < ε / 4 := by
      have hlt : 4 * C * r₀ ^ 2 / ε < (m : ℝ) :=
        lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      rw [div_lt_iff₀ hmpos]
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    have hTm_cont : Continuous (fun t : ℝ ↦ gleasonNorm D.U₀ (T m t * (T m t₀)⁻¹)) := by
      have hTcont : Continuous (fun t : ℝ ↦ T m t) :=
        ((α.continuous.comp (continuous_id.div_const _)).mul
          (β.continuous.comp (continuous_id.div_const _))).pow m
      exact (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).comp (hTcont.mul continuous_const)
    have hTm_nhds : {t : ℝ | gleasonNorm D.U₀ (T m t * (T m t₀)⁻¹) < ε / 2} ∈ 𝓝 t₀ := by
      have h1 : {z : ℝ | dist z 0 < ε / 2} ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      have hpre := hTm_cont.continuousAt.preimage_mem_nhds
        (by simpa [gleasonNorm_one] using h1 : _ ∈ 𝓝 (gleasonNorm D.U₀ (T m t₀ * (T m t₀)⁻¹)))
      refine Filter.mem_of_superset hpre fun t ht ↦ ?_
      have : |gleasonNorm D.U₀ (T m t * (T m t₀)⁻¹)| < ε / 2 := by
        simpa [Real.dist_eq] using ht
      rwa [abs_of_nonneg (gleasonNorm_nonneg D.U₀ _)] at this
    have hball : {t : ℝ | |t| < r₀} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds ht₀
    refine Filter.mem_of_superset (Filter.inter_mem hball hTm_nhds) fun t ⟨htr, htm⟩ ↦ ?_
    change dist (gleasonNorm D.U₀ (L t * (L t₀)⁻¹)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg D.U₀ _)]
    have hid : L t * (L t₀)⁻¹ =
        (L t * (T m t)⁻¹) * (T m t * (T m t₀)⁻¹) * (L t₀ * (T m t₀)⁻¹)⁻¹ := by group
    rw [hid]
    have h1 := gleasonNorm_mul_le D.U₀ ((L t * (T m t)⁻¹) * (T m t * (T m t₀)⁻¹))
      (L t₀ * (T m t₀)⁻¹)⁻¹
    have h2 := gleasonNorm_mul_le D.U₀ (L t * (T m t)⁻¹) (T m t * (T m t₀)⁻¹)
    rw [gleasonNorm_inv D.inv_U₀] at h1
    have ha1 : gleasonNorm D.U₀ (L t * (T m t)⁻¹) ≤ C * t ^ 2 / (m : ℝ) :=
      hL_approx (hr₀_dom t (le_of_lt htr)) (Nat.succ_pos N)
    have ha2 : gleasonNorm D.U₀ (L t₀ * (T m t₀)⁻¹) ≤ C * t₀ ^ 2 / (m : ℝ) :=
      hL_approx (hr₀_dom t₀ (le_of_lt ht₀)) (Nat.succ_pos N)
    have ht2 : t ^ 2 ≤ r₀ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr₀pos]; exact le_of_lt htr)
    have ht02 : t₀ ^ 2 ≤ r₀ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr₀pos]; exact le_of_lt ht₀)
    have hb1 : C * t ^ 2 / (m : ℝ) ≤ C * r₀ ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hCnn) (le_of_lt hmpos)
    have hb2 : C * t₀ ^ 2 / (m : ℝ) ≤ C * r₀ ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht02 hCnn) (le_of_lt hmpos)
    have htm' : gleasonNorm D.U₀ (T m t * (T m t₀)⁻¹) < ε / 2 := htm
    linarith
  -- Local additivity on `(-r₀ / 2, r₀ / 2)` via dyadic rationals.
  have hL_add : ∀ s t : ℝ, |s| < r₀ / 2 → |t| < r₀ / 2 → L (s + t) = L s * L t := fun s t hs ht ↦ by
    have hst : |s + t| < r₀ := lt_of_le_of_lt (abs_add_le s t) (by linarith)
    let f : ℕ → ℝ := fun k ↦ ((⌊s * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
    let g : ℕ → ℝ := fun k ↦ ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
    have hf : Tendsto f atTop (𝓝 s) := tendsto_dyadic_floor s
    have hg : Tendsto g atTop (𝓝 t) := tendsto_dyadic_floor t
    have hfg : Tendsto (fun k ↦ f k + g k) atTop (𝓝 (s + t)) := hf.add hg
    have hlim1 : Tendsto (fun k ↦ L (f k + g k)) atTop (𝓝 (L (s + t))) :=
      (hL_contOn (s + t) hst).tendsto.comp hfg
    have hlim2 : Tendsto (fun k ↦ L (f k) * L (g k)) atTop (𝓝 (L s * L t)) :=
      ((hL_contOn s (by linarith)).tendsto.comp hf).mul
        ((hL_contOn t (by linarith)).tendsto.comp hg)
    have hev_eq : ∀ᶠ k in atTop, L (f k + g k) = L (f k) * L (g k) := by
      have hf_sm : ∀ᶠ k in atTop, |f k| < r₀ / 2 :=
        hf.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds hs)
      have hg_sm : ∀ᶠ k in atTop, |g k| < r₀ / 2 :=
        hg.eventually ((isOpen_lt continuous_abs continuous_const).mem_nhds ht)
      refine (hf_sm.and hg_sm).mono fun k ⟨hfk, hgk⟩ ↦ ?_
      have hfk_dom : M * |((⌊s * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k)| ≤ D.δ / 2 := by
        have heq : ((⌊s * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k) = f k := by
          dsimp [f]; ring
        rw [heq]; exact hr₀_dom _ (by linarith)
      have hgk_dom : M * |((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k)| ≤ D.δ / 2 := by
        have heq : ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k) = g k := by
          dsimp [g]; ring
        rw [heq]; exact hr₀_dom _ (by linarith)
      have hsum_dom : M * |(((⌊s * (2 : ℝ) ^ k⌋ + ⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ)) *
          (1 / (2 : ℝ) ^ k)| ≤ D.δ / 2 := by
        have heq : (((⌊s * (2 : ℝ) ^ k⌋ + ⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ)) * (1 / (2 : ℝ) ^ k) =
            f k + g k := by
          dsimp [f, g]; push_cast; ring
        rw [heq]
        exact hr₀_dom _ (le_trans (abs_add_le _ _) (by linarith))
      have hsum_eq : f k + g k =
          (((⌊s * (2 : ℝ) ^ k⌋ + ⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ)) * (1 / (2 : ℝ) ^ k) := by
        dsimp [f, g]; push_cast; ring
      have hf_eq : f k = ((⌊s * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k) := by
        dsimp [f]; ring
      have hg_eq : g k = ((⌊t * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) * (1 / (2 : ℝ) ^ k) := by
        dsimp [g]; ring
      rw [hsum_eq, hL_int_mul _ hsum_dom, zpow_add, ← hL_int_mul _ hfk_dom,
        ← hL_int_mul _ hgk_dom, ← hf_eq, ← hg_eq]
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (hev_eq.mono fun _ h ↦ h.symm))
  -- Global extension `γfun t := (L (t / m)) ^ m` for `m` large enough that `|t| / m < r₀ / 4`.
  let mOf : ℝ → ℕ := fun t ↦ Nat.ceil (4 * |t| / r₀) + 1
  have hmOf_pos : ∀ t : ℝ, 0 < mOf t := fun t ↦ Nat.succ_pos _
  have hmOf_small : ∀ t : ℝ, |t / (mOf t : ℝ)| < r₀ / 4 := fun t ↦ by
    have hmpos : (0 : ℝ) < (mOf t : ℝ) := by exact_mod_cast hmOf_pos t
    rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    have hgt : 4 * |t| / r₀ < (mOf t : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    have := (div_lt_iff₀ hr₀pos).mp hgt
    linarith
  have hpow_indep : ∀ (t : ℝ) (m₁ m₂ : ℕ), 0 < m₁ → 0 < m₂ →
      |t / (m₁ : ℝ)| ≤ r₀ → |t / (m₂ : ℝ)| ≤ r₀ →
      (L (t / (m₁ : ℝ))) ^ m₁ = (L (t / (m₂ : ℝ))) ^ m₂ := fun t m₁ m₂ hm₁ hm₂ h₁ h₂ ↦ by
    have hm₁R : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
    have hm₂R : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
    have heq₁ : (m₂ : ℝ) * (t / ((m₁ * m₂ : ℕ) : ℝ)) = t / (m₁ : ℝ) := by
      push_cast; field_simp [ne_of_gt hm₁R, ne_of_gt hm₂R]
    have heq₂ : (m₁ : ℝ) * (t / ((m₁ * m₂ : ℕ) : ℝ)) = t / (m₂ : ℝ) := by
      push_cast; field_simp [ne_of_gt hm₁R, ne_of_gt hm₂R]
    have hL₁ : L (t / (m₁ : ℝ)) = (L (t / ((m₁ * m₂ : ℕ) : ℝ))) ^ m₂ := by
      rw [← heq₁]; exact hL_nat_mul hm₂ (by rw [heq₁]; exact hr₀_dom _ h₁)
    have hL₂ : L (t / (m₂ : ℝ)) = (L (t / ((m₁ * m₂ : ℕ) : ℝ))) ^ m₁ := by
      rw [← heq₂]; exact hL_nat_mul hm₁ (by rw [heq₂]; exact hr₀_dom _ h₂)
    rw [hL₁, hL₂, ← pow_mul, ← pow_mul, mul_comm]
  let γfun : ℝ → G := fun t ↦ (L (t / (mOf t : ℝ))) ^ (mOf t)
  have hγ_eq_L : ∀ {t : ℝ}, M * |t| ≤ D.δ / 2 → γfun t = L t := fun {t} ht ↦ by
    dsimp [γfun]
    have hmpos : (0 : ℝ) < (mOf t : ℝ) := by exact_mod_cast hmOf_pos t
    have heq : ((mOf t : ℕ) : ℝ) * (t / (mOf t : ℝ)) = t := mul_div_cancel₀ t (ne_of_gt hmpos)
    exact (hL_nat_mul (hmOf_pos t) (by rwa [heq])).symm.trans (by rw [heq])
  have hγ_add : ∀ s t : ℝ, γfun (s + t) = γfun s * γfun t := fun s t ↦ by
    let m : ℕ := max (max (mOf s) (mOf t)) (mOf (s + t))
    have hmpos : 0 < m := lt_of_lt_of_le (hmOf_pos (s + t)) (le_max_right _ _)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hsm : |s / (m : ℝ)| < r₀ / 4 := by
      have hle : (mOf s : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
      rw [abs_div, abs_of_pos hmR]
      calc |s| / (m : ℝ) ≤ |s| / (mOf s : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg s) (by exact_mod_cast hmOf_pos s) hle
        _ = |s / (mOf s : ℝ)| := (by rw [abs_div, Nat.abs_cast])
        _ < r₀ / 4 := hmOf_small s
    have htm : |t / (m : ℝ)| < r₀ / 4 := by
      have hle : (mOf t : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
      rw [abs_div, abs_of_pos hmR]
      calc |t| / (m : ℝ) ≤ |t| / (mOf t : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg t) (by exact_mod_cast hmOf_pos t) hle
        _ = |t / (mOf t : ℝ)| := (by rw [abs_div, Nat.abs_cast])
        _ < r₀ / 4 := hmOf_small t
    have hstm : |(s + t) / (m : ℝ)| < r₀ / 4 := by
      have hle : (mOf (s + t) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right _ _
      rw [abs_div, abs_of_pos hmR]
      calc |s + t| / (m : ℝ) ≤ |s + t| / (mOf (s + t) : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast hmOf_pos (s + t)) hle
        _ = |(s + t) / (mOf (s + t) : ℝ)| := (by rw [abs_div, Nat.abs_cast])
        _ < r₀ / 4 := hmOf_small (s + t)
    have hγs : γfun s = (L (s / (m : ℝ))) ^ m :=
      hpow_indep s (mOf s) m (hmOf_pos s) hmpos (by linarith [hmOf_small s]) (by linarith)
    have hγt : γfun t = (L (t / (m : ℝ))) ^ m :=
      hpow_indep t (mOf t) m (hmOf_pos t) hmpos (by linarith [hmOf_small t]) (by linarith)
    have hγst : γfun (s + t) = (L ((s + t) / (m : ℝ))) ^ m :=
      hpow_indep (s + t) (mOf (s + t)) m (hmOf_pos (s + t)) hmpos
        (by linarith [hmOf_small (s + t)]) (by linarith)
    have hcomm : Commute (L (s / (m : ℝ))) (L (t / (m : ℝ))) := by
      change L (s / (m : ℝ)) * L (t / (m : ℝ)) = L (t / (m : ℝ)) * L (s / (m : ℝ))
      rw [← hL_add _ _ (by linarith) (by linarith), add_comm,
        hL_add _ _ (by linarith) (by linarith)]
    rw [hγst, hγs, hγt, add_div, hL_add _ _ (by linarith) (by linarith), hcomm.mul_pow]
  have hγ_cont : Continuous γfun := by
    have hcont0 : ContinuousAt γfun 0 := by
      have h0 : ContinuousAt L 0 := hL_contOn 0 (by simpa using hr₀pos)
      refine h0.congr ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa using hr₀pos : |(0 : ℝ)| < r₀)] with t ht
      exact (hγ_eq_L (hr₀_dom t (le_of_lt ht))).symm
    rw [continuous_iff_continuousAt]
    intro t₀
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ :=
        (continuous_id.sub continuous_const).continuousAt
      simpa using h.tendsto
    have h1 := ((continuous_const_mul (γfun t₀)).continuousAt.tendsto).comp
      (hcont0.tendsto.comp hshift)
    have hγ0 : γfun 0 = 1 := by rw [hγ_eq_L (by simp; linarith [D.δ_pos]), hL_zero]
    rw [hγ0, mul_one] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, ← hγ_add, add_sub_cancel]
  let γ : OneParam G := ⟨γfun, hγ_add, hγ_cont⟩
  have hγ_norm : oneParamNorm D.U₀ γ ≤ M := by
    refine oneParamNorm_le fun t ↦ ?_
    let m : ℕ := mOf t
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmOf_pos t
    have hsm : M * |t / (m : ℝ)| ≤ D.δ / 2 := hr₀_dom _ (by linarith [hmOf_small t])
    have hL_bd : gleasonNorm D.U₀ (L (t / (m : ℝ))) ≤ M * |t / (m : ℝ)| := by
      have hlim := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt.tendsto.comp
        (hL_tendsto hsm)
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc gleasonNorm D.U₀ (T (n + 1) (t / (m : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) * gleasonNorm D.U₀
              (α (t / (m : ℝ) / ((n + 1 : ℕ) : ℝ)) * β (t / (m : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
            gleasonNorm_pow_le D.U₀ _ (n + 1)
        _ ≤ ((n + 1 : ℕ) : ℝ) * (Mα * |t / (m : ℝ) / ((n + 1 : ℕ) : ℝ)| +
              Mβ * |t / (m : ℝ) / ((n + 1 : ℕ) : ℝ)|) :=
            mul_le_mul_of_nonneg_left
              (le_trans (gleasonNorm_mul_le D.U₀ _ _)
                (add_le_add (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α _)
                  (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β _)))
              (le_of_lt hnR)
        _ = M * |t / (m : ℝ)| := by
            rw [abs_div, abs_of_pos hnR]; dsimp [M]; field_simp [ne_of_gt hnR]
    change gleasonNorm D.U₀ ((L (t / (m : ℝ))) ^ m) ≤ M * |t|
    calc gleasonNorm D.U₀ ((L (t / (m : ℝ))) ^ m)
        ≤ (m : ℝ) * gleasonNorm D.U₀ (L (t / (m : ℝ))) := gleasonNorm_pow_le D.U₀ _ m
      _ ≤ (m : ℝ) * (M * |t / (m : ℝ)|) := mul_le_mul_of_nonneg_left hL_bd (le_of_lt hmR)
      _ = M * |t| := by rw [abs_div, abs_of_pos hmR]; field_simp [ne_of_gt hmR]
  refine ⟨γ, hγ_norm, fun t ht ↦ ?_⟩
  change gleasonNorm D.U₀ (γfun t * (α t * β t)⁻¹) ≤ C * t ^ 2
  rw [hγ_eq_L ht]
  have h := hL_approx ht Nat.zero_lt_one
  simpa [T] using h

/-- Trotter sum of two continuous one-parameter subgroups on an NSS group `G`. -/
noncomputable def trotterAdd [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β : OneParam G) : OneParam G :=
  Classical.choose (D.exists_trotterAdd α β)

theorem oneParamNorm_trotterAdd_le [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β : OneParam G) :
    oneParamNorm D.U₀ (D.trotterAdd α β) ≤ oneParamNorm D.U₀ α + oneParamNorm D.U₀ β :=
  (Classical.choose_spec (D.exists_trotterAdd α β)).1

theorem trotterAdd_approx [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β : OneParam G) {t : ℝ}
    (ht : (oneParamNorm D.U₀ α + oneParamNorm D.U₀ β) * |t| ≤ D.δ / 2) :
    gleasonNorm D.U₀ ((D.trotterAdd α β) t * (α t * β t)⁻¹) ≤
      D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 :=
  (Classical.choose_spec (D.exists_trotterAdd α β)).2 t ht

/-- Any `γ : OneParam G` matching `α t * β t` to order `O(t^2)` equals `D.trotterAdd α β`. -/
theorem eq_trotterAdd_of_O_sq [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    {α β γ : OneParam G} {B r : ℝ} (hr : 0 < r)
    (hB : ∀ t : ℝ, |t| < r → gleasonNorm D.U₀ (γ t * (α t * β t)⁻¹) ≤ B * t ^ 2) :
    γ = D.trotterAdd α β := by
  refine D.oneParam_eq_of_sub_o fun ε hε ↦ ?_
  let M : ℝ := oneParamNorm D.U₀ α + oneParamNorm D.U₀ β
  let B₁ : ℝ := D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β
  let Btot : ℝ := max B 0 + B₁ + 1
  have hBtot : 0 < Btot := by
    have hB₁ : 0 ≤ B₁ := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos))
        (oneParamNorm_nonneg D.mem_nhds_U₀ α)) (oneParamNorm_nonneg D.mem_nhds_U₀ β)
    dsimp [Btot]; linarith [le_max_right B 0]
  let r' : ℝ := min (min r (D.δ / (2 * (M + 1)))) (ε / Btot)
  have hMnn : 0 ≤ M := add_nonneg (oneParamNorm_nonneg D.mem_nhds_U₀ α)
    (oneParamNorm_nonneg D.mem_nhds_U₀ β)
  have hr'pos : 0 < r' := lt_min (lt_min hr (by positivity [D.δ_pos])) (by positivity)
  refine ⟨r', hr'pos, fun t htpos htlt ↦ ?_⟩
  have htr : |t| < r := lt_of_lt_of_le htlt (le_trans (min_le_left _ _) (min_le_left _ _))
  have htM : M * |t| ≤ D.δ / 2 := by
    have hle : |t| ≤ D.δ / (2 * (M + 1)) :=
      le_of_lt (lt_of_lt_of_le htlt (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h1 : M * (D.δ / (2 * (M + 1))) ≤ D.δ / 2 := by
      calc M * (D.δ / (2 * (M + 1))) ≤ (M + 1) * (D.δ / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity [D.δ_pos])
        _ = D.δ / 2 := by field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left hle hMnn) h1
  have hid : γ t * ((D.trotterAdd α β) t)⁻¹ =
      (γ t * (α t * β t)⁻¹) * ((D.trotterAdd α β) t * (α t * β t)⁻¹)⁻¹ := by group
  rw [hid]
  have h1 := gleasonNorm_mul_le D.U₀ (γ t * (α t * β t)⁻¹)
    ((D.trotterAdd α β) t * (α t * β t)⁻¹)⁻¹
  rw [gleasonNorm_inv D.inv_U₀] at h1
  have h2 := hB t htr
  have h3 := D.trotterAdd_approx α β htM
  have ht_eps : |t| ≤ ε / Btot := le_of_lt (lt_of_lt_of_le htlt (min_le_right _ _))
  have hsq : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
  calc gleasonNorm D.U₀ ((γ t * (α t * β t)⁻¹) * ((D.trotterAdd α β) t * (α t * β t)⁻¹)⁻¹)
      ≤ B * t ^ 2 + B₁ * t ^ 2 := by linarith
    _ ≤ Btot * t ^ 2 := by
        have hle : B + B₁ ≤ Btot := by dsimp [Btot]; linarith [le_max_left B 0]
        nlinarith [sq_nonneg t]
    _ = (Btot * |t|) * |t| := by rw [hsq]; ring
    _ ≤ ε * |t| := by
        have hle : Btot * |t| ≤ ε := (le_div_iff₀' hBtot).mp ht_eps
        exact mul_le_mul_of_nonneg_right hle (le_of_lt htpos)

theorem trotterAdd_comm [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β : OneParam G) :
    D.trotterAdd α β = D.trotterAdd β α := by
  let M : ℝ := oneParamNorm D.U₀ α + oneParamNorm D.U₀ β
  have hMnn : 0 ≤ M := add_nonneg (oneParamNorm_nonneg D.mem_nhds_U₀ α)
    (oneParamNorm_nonneg D.mem_nhds_U₀ β)
  let r : ℝ := D.δ / (2 * (M + 1))
  have hrpos : 0 < r := by positivity [D.δ_pos]
  refine D.eq_trotterAdd_of_O_sq
    (B := (D.cConj ^ 2 + 1) * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β) hrpos
    fun t ht ↦ ?_
  have htM : M * |t| ≤ D.δ / 2 := by
    have h1 : M * r ≤ D.δ / 2 := by
      dsimp [r]
      calc M * (D.δ / (2 * (M + 1))) ≤ (M + 1) * (D.δ / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity [D.δ_pos])
        _ = D.δ / 2 := by field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt ht) hMnn) h1
  have hαU : α t ∈ D.U₀ := D.mem_of_norm_lt (by
    have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α t
    have hβ := oneParamNorm_nonneg D.mem_nhds_U₀ β
    nlinarith [abs_nonneg t, D.δ_pos])
  have hβU : β t ∈ D.U₀ := D.mem_of_norm_lt (by
    have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β t
    have hα := oneParamNorm_nonneg D.mem_nhds_U₀ α
    nlinarith [abs_nonneg t, D.δ_pos])
  have hid : (D.trotterAdd α β) t * (β t * α t)⁻¹ =
      ((D.trotterAdd α β) t * (α t * β t)⁻¹) * (α t * β t * (α t)⁻¹ * (β t)⁻¹) := by group
  rw [hid]
  have h1 := gleasonNorm_mul_le D.U₀ ((D.trotterAdd α β) t * (α t * β t)⁻¹)
    (α t * β t * (α t)⁻¹ * (β t)⁻¹)
  have h2 := D.trotterAdd_approx α β htM
  have h3 := D.comm_le (α t) hαU (β t) hβU
  have hαt := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α t
  have hβt := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ β t
  have hprod : gleasonNorm D.U₀ (α t) * gleasonNorm D.U₀ (β t) ≤
      oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 := by
    have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    calc gleasonNorm D.U₀ (α t) * gleasonNorm D.U₀ (β t)
        ≤ (oneParamNorm D.U₀ α * |t|) * (oneParamNorm D.U₀ β * |t|) :=
          mul_le_mul hαt hβt (gleasonNorm_nonneg D.U₀ _)
            (mul_nonneg (oneParamNorm_nonneg D.mem_nhds_U₀ α) (abs_nonneg t))
      _ = oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 := by rw [← hsq]; ring
  have hcomm_bd : D.cComm * gleasonNorm D.U₀ (α t) * gleasonNorm D.U₀ (β t) ≤
      D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hprod (le_of_lt D.cComm_pos)
    linarith
  linarith

theorem trotterAdd_trivial [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α : OneParam G) :
    D.trotterAdd α OneParam.trivial = α := by
  symm
  refine D.eq_trotterAdd_of_O_sq (B := 0) zero_lt_one fun t _ ↦ ?_
  simp [gleasonNorm_one]

theorem trivial_trotterAdd [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α : OneParam G) :
    D.trotterAdd OneParam.trivial α = α := by
  rw [D.trotterAdd_comm, D.trotterAdd_trivial]

theorem trotterAdd_neg [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α : OneParam G) :
    D.trotterAdd α (α.scale (-1)) = OneParam.trivial := by
  symm
  refine D.eq_trotterAdd_of_O_sq (B := 0) zero_lt_one fun t _ ↦ ?_
  simp [OneParam.scale_apply, OneParam.map_neg, gleasonNorm_one]

theorem trotterAdd_assoc [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (α β γ : OneParam G) :
    D.trotterAdd (D.trotterAdd α β) γ = D.trotterAdd α (D.trotterAdd β γ) := by
  let Mα := oneParamNorm D.U₀ α
  let Mβ := oneParamNorm D.U₀ β
  let Mγ := oneParamNorm D.U₀ γ
  have hMα : 0 ≤ Mα := oneParamNorm_nonneg D.mem_nhds_U₀ α
  have hMβ : 0 ≤ Mβ := oneParamNorm_nonneg D.mem_nhds_U₀ β
  have hMγ : 0 ≤ Mγ := oneParamNorm_nonneg D.mem_nhds_U₀ γ
  let M := Mα + Mβ + Mγ
  have hMnn : 0 ≤ M := by positivity
  let r : ℝ := D.δ / (2 * (M + 1))
  have hrpos : 0 < r := by positivity [D.δ_pos]
  let B : ℝ := D.cConj ^ 2 * D.cComm * ((Mα + Mβ) * Mγ + Mα * Mβ + D.cConj * Mβ * Mγ)
  refine D.eq_trotterAdd_of_O_sq (B := B) hrpos fun t ht ↦ ?_
  have htM : M * |t| ≤ D.δ / 2 := by
    have h1 : M * r ≤ D.δ / 2 := by
      dsimp [r]
      calc M * (D.δ / (2 * (M + 1))) ≤ (M + 1) * (D.δ / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity [D.δ_pos])
        _ = D.δ / 2 := by field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt ht) hMnn) h1
  have hαβ_norm := D.oneParamNorm_trotterAdd_le α β
  have hβγ_norm := D.oneParamNorm_trotterAdd_le β γ
  have ht_αβ_γ : (oneParamNorm D.U₀ (D.trotterAdd α β) + Mγ) * |t| ≤ D.δ / 2 := by
    nlinarith [abs_nonneg t]
  have ht_αβ : (Mα + Mβ) * |t| ≤ D.δ / 2 := by nlinarith [abs_nonneg t]
  have ht_βγ : (Mβ + Mγ) * |t| ≤ D.δ / 2 := by nlinarith [abs_nonneg t]
  have hαU : α t ∈ D.U₀ := D.mem_of_norm_lt (by
    have h := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ α t
    nlinarith [abs_nonneg t, D.δ_pos])
  have hid : (D.trotterAdd (D.trotterAdd α β) γ) t * (α t * (D.trotterAdd β γ) t)⁻¹ =
      ((D.trotterAdd (D.trotterAdd α β) γ) t * ((D.trotterAdd α β) t * γ t)⁻¹) *
      ((D.trotterAdd α β) t * (α t * β t)⁻¹) *
      (α t * ((D.trotterAdd β γ) t * (β t * γ t)⁻¹)⁻¹ * (α t)⁻¹) := by group
  rw [hid]
  have htri1 := gleasonNorm_mul_le D.U₀
    (((D.trotterAdd (D.trotterAdd α β) γ) t * ((D.trotterAdd α β) t * γ t)⁻¹) *
      ((D.trotterAdd α β) t * (α t * β t)⁻¹))
    (α t * ((D.trotterAdd β γ) t * (β t * γ t)⁻¹)⁻¹ * (α t)⁻¹)
  have htri2 := gleasonNorm_mul_le D.U₀
    ((D.trotterAdd (D.trotterAdd α β) γ) t * ((D.trotterAdd α β) t * γ t)⁻¹)
    ((D.trotterAdd α β) t * (α t * β t)⁻¹)
  have h1 := D.trotterAdd_approx (D.trotterAdd α β) γ ht_αβ_γ
  have h2 := D.trotterAdd_approx α β ht_αβ
  have h3 := D.trotterAdd_approx β γ ht_βγ
  have hconj := D.conj_le (α t) hαU ((D.trotterAdd β γ) t * (β t * γ t)⁻¹)⁻¹
  rw [gleasonNorm_inv D.inv_U₀] at hconj
  have h1' : D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ (D.trotterAdd α β) * Mγ * t ^ 2 ≤
      D.cConj ^ 2 * D.cComm * (Mα + Mβ) * Mγ * t ^ 2 := by
    have hnn : 0 ≤ D.cConj ^ 2 * D.cComm := mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
    have hle1 := mul_le_mul_of_nonneg_left hαβ_norm hnn
    have hle2 := mul_le_mul_of_nonneg_right hle1 hMγ
    exact mul_le_mul_of_nonneg_right hle2 (sq_nonneg t)
  have h3' : D.cConj * gleasonNorm D.U₀ ((D.trotterAdd β γ) t * (β t * γ t)⁻¹) ≤
      D.cConj * (D.cConj ^ 2 * D.cComm * Mβ * Mγ * t ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (le_of_lt D.cConj_pos)
  have hBsum : D.cConj ^ 2 * D.cComm * (Mα + Mβ) * Mγ * t ^ 2 +
      D.cConj ^ 2 * D.cComm * Mα * Mβ * t ^ 2 +
      D.cConj * (D.cConj ^ 2 * D.cComm * Mβ * Mγ * t ^ 2) = B * t ^ 2 := by
    dsimp [B]; ring
  linarith

theorem scale_trotterAdd [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (c : ℝ) (α β : OneParam G) :
    (D.trotterAdd α β).scale c = D.trotterAdd (α.scale c) (β.scale c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : ∀ γ : OneParam G, γ.scale 0 = OneParam.trivial := fun γ ↦ by ext t; simp
    rw [h0, h0, h0, D.trotterAdd_trivial]
  · let M := oneParamNorm D.U₀ α + oneParamNorm D.U₀ β
    have hMnn : 0 ≤ M := add_nonneg (oneParamNorm_nonneg D.mem_nhds_U₀ α)
      (oneParamNorm_nonneg D.mem_nhds_U₀ β)
    let r : ℝ := D.δ / (2 * (M + 1) * |c|)
    have hrpos : 0 < r := by positivity [D.δ_pos, abs_pos.mpr hc]
    refine D.eq_trotterAdd_of_O_sq
      (B := D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ α * oneParamNorm D.U₀ β * c ^ 2)
      hrpos fun t ht ↦ ?_
    have hct : M * |c * t| ≤ D.δ / 2 := by
      rw [abs_mul]
      have h1 : |c| * |t| ≤ D.δ / (2 * (M + 1)) := by
        have h := mul_le_mul_of_nonneg_left (le_of_lt ht) (abs_nonneg c)
        have hcancel : |c| * r = D.δ / (2 * (M + 1)) := by
          dsimp [r]; field_simp [ne_of_gt (abs_pos.mpr hc)]
        linarith
      have h2 : M * (D.δ / (2 * (M + 1))) ≤ D.δ / 2 := by
        calc M * (D.δ / (2 * (M + 1))) ≤ (M + 1) * (D.δ / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity [D.δ_pos])
          _ = D.δ / 2 := by field_simp [ne_of_gt (show 0 < M + 1 by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left h1 hMnn) h2
    have h := D.trotterAdd_approx α β hct
    simpa [OneParam.scale_apply, mul_pow, mul_assoc] using h

theorem add_scale [IsTopologicalGroup G] [T2Space G] (D : GleasonFrame G)
    (a b : ℝ) (α : OneParam G) :
    α.scale (a + b) = D.trotterAdd (α.scale a) (α.scale b) := by
  refine D.eq_trotterAdd_of_O_sq (B := 0) zero_lt_one fun t _ ↦ ?_
  have heq : α ((a + b) * t) = α (a * t) * α (b * t) := by rw [add_mul, α.map_add]
  simp [OneParam.scale_apply, heq, gleasonNorm_one]

theorem mul_scale (a b : ℝ) (α : OneParam G) :
    (α.scale b).scale a = α.scale (a * b) := by
  ext t; simp [OneParam.scale_apply, mul_assoc, mul_comm a b]

theorem one_scale (α : OneParam G) : α.scale 1 = α := by
  ext t; simp [OneParam.scale_apply]

end GleasonFrame

end TrotterAdd

/-! ### Normed Real Vector Space `LieSpace D` and Finite Dimensionality -/

section LieSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Wrapper equipping `OneParam G` with the normed real vector space structure induced by
`D : GleasonFrame G` (Trotter addition, rescaling, and `oneParamNorm D.U₀`). -/
@[ext] structure LieSpace (D : GleasonFrame G) where
  /-- Underlying continuous one-parameter subgroup. -/
  val : OneParam G

namespace LieSpace

variable [IsTopologicalGroup G] [T2Space G] {D : GleasonFrame G}

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LieSpace D) where
  add x y := ⟨D.trotterAdd x.val y.val⟩
  zero := ⟨OneParam.trivial⟩
  neg x := ⟨x.val.scale (-1)⟩
  sub x y := ⟨D.trotterAdd x.val (y.val.scale (-1))⟩
  sub_eq_add_neg _ _ := rfl
  nsmul n x := ⟨x.val.scale (n : ℝ)⟩
  nsmul_zero x := LieSpace.ext (by
    change x.val.scale ((0 : ℕ) : ℝ) = OneParam.trivial
    ext t; simp [OneParam.scale_apply])
  nsmul_succ n x := LieSpace.ext (by
    change x.val.scale ((n + 1 : ℕ) : ℝ) = D.trotterAdd (x.val.scale (n : ℝ)) x.val
    rw [Nat.cast_succ, D.add_scale, GleasonFrame.one_scale])
  zsmul z x := ⟨x.val.scale (z : ℝ)⟩
  zsmul_zero' x := LieSpace.ext (by
    change x.val.scale ((0 : ℤ) : ℝ) = OneParam.trivial
    ext t; simp [OneParam.scale_apply])
  zsmul_succ' n x := LieSpace.ext (by
    change x.val.scale ((Int.ofNat n.succ : ℤ) : ℝ) =
      D.trotterAdd (x.val.scale ((Int.ofNat n : ℤ) : ℝ)) x.val
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [D.add_scale, GleasonFrame.one_scale])
  zsmul_neg' n x := LieSpace.ext (by
    change x.val.scale ((Int.negSucc n : ℤ) : ℝ) = (x.val.scale ((n + 1 : ℕ) : ℝ)).scale (-1)
    rw [GleasonFrame.mul_scale]
    ext t
    simp only [OneParam.scale_apply]
    congr 1
    push_cast
    ring)
  add_assoc x y z := LieSpace.ext (D.trotterAdd_assoc x.val y.val z.val)
  zero_add x := LieSpace.ext (D.trivial_trotterAdd x.val)
  add_zero x := LieSpace.ext (D.trotterAdd_trivial x.val)
  add_comm x y := LieSpace.ext (D.trotterAdd_comm x.val y.val)
  neg_add_cancel x := LieSpace.ext (by
    change D.trotterAdd (x.val.scale (-1)) x.val = OneParam.trivial
    rw [D.trotterAdd_comm]
    exact D.trotterAdd_neg x.val)
  norm x := oneParamNorm D.U₀ x.val
  dist x y := oneParamNorm D.U₀ (D.trotterAdd (x.val.scale (-1)) y.val)
  dist_self x := by
    rw [D.trotterAdd_comm, D.trotterAdd_neg]
    exact oneParamNorm_trivial D.U₀
  dist_comm x y := by
    have heq : D.trotterAdd (y.val.scale (-1)) x.val =
        (D.trotterAdd (x.val.scale (-1)) y.val).scale (-1) := by
      rw [D.scale_trotterAdd, GleasonFrame.mul_scale, neg_mul_neg, one_mul, GleasonFrame.one_scale,
        D.trotterAdd_comm]
    rw [heq, oneParamNorm_scale D.mem_nhds_U₀, abs_neg, abs_one, one_mul]
  dist_triangle x y z := by
    have heq : D.trotterAdd (x.val.scale (-1)) z.val =
        D.trotterAdd (D.trotterAdd (x.val.scale (-1)) y.val)
          (D.trotterAdd (y.val.scale (-1)) z.val) := by
      calc D.trotterAdd (x.val.scale (-1)) z.val
          = D.trotterAdd (x.val.scale (-1)) (D.trotterAdd OneParam.trivial z.val) := by
              rw [D.trivial_trotterAdd]
        _ = D.trotterAdd (x.val.scale (-1))
              (D.trotterAdd (D.trotterAdd y.val (y.val.scale (-1))) z.val) := by
              rw [D.trotterAdd_neg]
        _ = D.trotterAdd (x.val.scale (-1))
              (D.trotterAdd y.val (D.trotterAdd (y.val.scale (-1)) z.val)) := by
              rw [D.trotterAdd_assoc]
        _ = D.trotterAdd (D.trotterAdd (x.val.scale (-1)) y.val)
              (D.trotterAdd (y.val.scale (-1)) z.val) := by
              rw [← D.trotterAdd_assoc]
    rw [heq]
    exact D.oneParamNorm_trotterAdd_le _ _
  eq_of_dist_eq_zero {x y} h := by
    have h0 : D.trotterAdd (x.val.scale (-1)) y.val = OneParam.trivial :=
      (D.oneParamNorm_eq_zero_iff _).mp h
    refine LieSpace.ext ?_
    calc x.val = D.trotterAdd x.val OneParam.trivial := (D.trotterAdd_trivial _).symm
      _ = D.trotterAdd x.val (D.trotterAdd (x.val.scale (-1)) y.val) := by rw [h0]
      _ = D.trotterAdd (D.trotterAdd x.val (x.val.scale (-1))) y.val :=
            (D.trotterAdd_assoc _ _ _).symm
      _ = D.trotterAdd OneParam.trivial y.val := by rw [D.trotterAdd_neg]
      _ = y.val := D.trivial_trotterAdd _
  dist_eq _ _ := rfl

@[simp] theorem zero_val : (0 : LieSpace D).val = OneParam.trivial := rfl

@[simp] theorem add_val (x y : LieSpace D) : (x + y).val = D.trotterAdd x.val y.val := rfl

@[simp] theorem neg_val (x : LieSpace D) : (-x).val = x.val.scale (-1) := rfl

@[simp] theorem sub_val (x y : LieSpace D) :
    (x - y).val = D.trotterAdd x.val (y.val.scale (-1)) := rfl

@[simp] theorem norm_def (x : LieSpace D) : ‖x‖ = oneParamNorm D.U₀ x.val := rfl

noncomputable instance instNormedSpace : NormedSpace ℝ (LieSpace D) where
  smul c x := ⟨x.val.scale c⟩
  one_smul x := LieSpace.ext (GleasonFrame.one_scale x.val)
  mul_smul a b x := LieSpace.ext (GleasonFrame.mul_scale a b x.val).symm
  smul_zero c := LieSpace.ext (by
    change OneParam.trivial.scale c = OneParam.trivial
    ext t; simp [OneParam.scale_apply])
  smul_add c x y := LieSpace.ext (D.scale_trotterAdd c x.val y.val)
  add_smul a b x := LieSpace.ext (D.add_scale a b x.val)
  zero_smul x := LieSpace.ext (by
    change x.val.scale 0 = OneParam.trivial
    ext t; simp [OneParam.scale_apply])
  norm_smul_le c x := by
    change oneParamNorm D.U₀ (x.val.scale c) ≤ ‖c‖ * oneParamNorm D.U₀ x.val
    rw [oneParamNorm_scale D.mem_nhds_U₀, Real.norm_eq_abs]

@[simp] theorem smul_val (c : ℝ) (x : LieSpace D) : (c • x).val = x.val.scale c := rfl

/-- Helper: pointwise ultrafilter limit of a uniformly norm-bounded ultrafilter in `LieSpace D`. -/
private lemma exists_pointwise_limit_of_closedBall (D : GleasonFrame G) {r : ℝ} (hr : 0 ≤ r)
    {f : Ultrafilter (LieSpace D)} (hf : Metric.closedBall (0 : LieSpace D) r ∈ f) :
    ∃ γ₀ : LieSpace D, ‖γ₀‖ ≤ r ∧
      ∀ t : ℝ, Tendsto (fun x : LieSpace D ↦ x.val t) (f : Filter (LieSpace D)) (𝓝 (γ₀.val t)) := by
  have hpow_comp : ∀ m : ℕ, IsCompact (D.U₀ ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact ih.mul D.isCompact_U₀
  have hpt : ∀ t : ℝ, ∃ y : G,
      Tendsto (fun x : LieSpace D ↦ x.val t) (f : Filter (LieSpace D)) (𝓝 y) := fun t ↦ by
    let m : ℕ := Nat.ceil (2 * r * |t| / D.δ) + 1
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmem : ∀ᶠ x in (f : Filter (LieSpace D)), x.val t ∈ D.U₀ ^ m := by
      refine Filter.mem_of_superset hf fun x hx ↦ ?_
      change x.val t ∈ D.U₀ ^ m
      have hxnorm : oneParamNorm D.U₀ x.val ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_def] using hx
      have hdiv : x.val t = (x.val (t / (m : ℝ))) ^ m := by
        rw [← x.val.map_nat_mul, mul_div_cancel₀ t (ne_of_gt hmpos)]
      rw [hdiv]
      refine Set.pow_mem_pow (D.mem_of_norm_lt ?_)
      have h1 := gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ x.val (t / (m : ℝ))
      rw [abs_div, abs_of_pos hmpos] at h1
      have hmgt : 2 * r * |t| / D.δ < (m : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
      have hmul : 2 * r * |t| < (m : ℝ) * D.δ := (div_lt_iff₀ D.δ_pos).mp hmgt
      have hdiv_lt : r * (|t| / (m : ℝ)) < D.δ := by
        have hlt : r * |t| < (m : ℝ) * D.δ := by nlinarith [mul_nonneg hr (abs_nonneg t)]
        rw [← mul_div_assoc, div_lt_iff₀ hmpos]
        linarith
      calc gleasonNorm D.U₀ (x.val (t / (m : ℝ)))
          ≤ oneParamNorm D.U₀ x.val * (|t| / (m : ℝ)) := h1
        _ ≤ r * (|t| / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hxnorm (div_nonneg (abs_nonneg t) (le_of_lt hmpos))
        _ < D.δ := hdiv_lt
    have hmap : D.U₀ ^ m ∈ f.map (fun x : LieSpace D ↦ x.val t) := hmem
    obtain ⟨y, -, hy⟩ := (hpow_comp m).ultrafilter_le_nhds (f.map (fun x : LieSpace D ↦ x.val t))
      (Filter.le_principal_iff.mpr hmap)
    exact ⟨y, hy⟩
  choose γfun hγlim using hpt
  have hadd : ∀ s t : ℝ, γfun (s + t) = γfun s * γfun t := fun s t ↦ by
    have hmul := (hγlim s).mul (hγlim t)
    have heq : (fun x : LieSpace D ↦ x.val s * x.val t) = fun x ↦ x.val (s + t) := by
      ext x; exact (x.val.map_add s t).symm
    rw [heq] at hmul
    exact tendsto_nhds_unique (hγlim (s + t)) hmul
  have hnorm_le : ∀ t : ℝ, gleasonNorm D.U₀ (γfun t) ≤ r * |t| := fun t ↦ by
    have hlim := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt.tendsto.comp
      (hγlim t)
    refine le_of_tendsto hlim (Filter.mem_of_superset hf fun x hx ↦ ?_)
    have hxnorm : oneParamNorm D.U₀ x.val ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_def] using hx
    exact le_trans (gleasonNorm_le_oneParamNorm_mul D.mem_nhds_U₀ x.val t)
      (mul_le_mul_of_nonneg_right hxnorm (abs_nonneg t))
  have hγ0 : γfun 0 = 1 := by
    have h := hnorm_le 0
    simp only [abs_zero, mul_zero] at h
    exact (D.norm_eq_zero_iff (γfun 0)).mp (le_antisymm h (gleasonNorm_nonneg D.U₀ _))
  have hcont : Continuous γfun := by
    have hcont0 : ContinuousAt γfun 0 := by
      rw [ContinuousAt, hγ0]
      refine D.tendsto_of_tendsto_gleasonNorm ?_
      have h0 : Tendsto (fun t : ℝ ↦ r * |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.const_mul r).continuousAt (x := (0 : ℝ)) |>.tendsto
      refine squeeze_zero (fun t ↦ gleasonNorm_nonneg D.U₀ _) (fun t ↦ ?_) h0
      simpa using hnorm_le t
    rw [continuous_iff_continuousAt]
    intro t₀
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ :=
        (continuous_id.sub continuous_const).continuousAt
      simpa using h.tendsto
    have h1 := ((continuous_const_mul (γfun t₀)).continuousAt.tendsto).comp
      (hcont0.tendsto.comp hshift)
    rw [hγ0, mul_one] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, ← hadd, add_sub_cancel]
  let γ₀ : LieSpace D := ⟨⟨γfun, hadd, hcont⟩⟩
  refine ⟨γ₀, oneParamNorm_le hnorm_le, hγlim⟩

/-- **Compactness of Closed Balls in `LieSpace D`**: the closed ball of radius `D.δ / 4` around `0`
is compact in `LieSpace D`. -/
theorem isCompact_closedBall (D : GleasonFrame G) :
    IsCompact (Metric.closedBall (0 : LieSpace D) (D.δ / 4)) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf_le
  have hf : Metric.closedBall (0 : LieSpace D) (D.δ / 4) ∈ f :=
    Filter.le_principal_iff.mp hf_le
  have hrpos : 0 < D.δ / 4 := by linarith [D.δ_pos]
  obtain ⟨γ₀, hγ₀norm, hγ₀lim⟩ := exists_pointwise_limit_of_closedBall D (le_of_lt hrpos) hf
  refine ⟨γ₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hγ₀norm, ?_⟩
  -- Push `f` forward under `x ↦ x - γ₀` into `closedBall 0 (D.δ / 2)`.
  let g : Ultrafilter (LieSpace D) := f.map (fun x : LieSpace D ↦ x - γ₀)
  have hg : Metric.closedBall (0 : LieSpace D) (D.δ / 2) ∈ g := by
    change {x : LieSpace D | x - γ₀ ∈ Metric.closedBall (0 : LieSpace D) (D.δ / 2)} ∈ f
    refine Filter.mem_of_superset hf fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have htri : ‖x - γ₀‖ ≤ ‖x‖ + ‖γ₀‖ := norm_sub_le x γ₀
    linarith
  obtain ⟨η₀, -, hη₀lim⟩ :=
    exists_pointwise_limit_of_closedBall D (by linarith [D.δ_pos]) hg
  -- By `trotterAdd_approx`, `η₀ t` is `O(t^2)`, hence `η₀ = 0`.
  have hη₀_zero : η₀ = 0 := by
    refine LieSpace.ext (D.oneParam_eq_of_sub_o fun ε hε ↦ ?_)
    let B : ℝ := D.cConj ^ 2 * D.cComm * (D.δ / 4) * (D.δ / 4)
    have hBnn : 0 ≤ B := by positivity [D.cComm_pos, D.δ_pos]
    let r' : ℝ := min 1 (ε / (B + 1))
    have hr'pos : 0 < r' := lt_min zero_lt_one (by positivity)
    refine ⟨r', hr'pos, fun t htpos htlt ↦ ?_⟩
    have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
    have ht_eps : |t| ≤ ε / (B + 1) := le_of_lt (lt_of_lt_of_le htlt (min_le_right _ _))
    have hlim_lhs : Tendsto (fun x : LieSpace D ↦
        gleasonNorm D.U₀ ((x - γ₀).val t * (x.val t * (γ₀.val t)⁻¹)⁻¹))
        (f : Filter (LieSpace D)) (𝓝 (gleasonNorm D.U₀ (η₀.val t))) := by
      have h1 : Tendsto (fun x : LieSpace D ↦ (x - γ₀).val t)
          (f : Filter (LieSpace D)) (𝓝 (η₀.val t)) := hη₀lim t
      have h2 : Tendsto (fun x : LieSpace D ↦ (x.val t * (γ₀.val t)⁻¹)⁻¹)
          (f : Filter (LieSpace D)) (𝓝 1) := by
        have hmul := (hγ₀lim t).mul (tendsto_const_nhds (x := (γ₀.val t)⁻¹))
        rw [mul_inv_cancel] at hmul
        have hinv := (continuous_inv.continuousAt (x := (1 : G))).tendsto.comp hmul
        simpa only [Function.comp_def, inv_one] using hinv
      have hprod := h1.mul h2
      rw [mul_one] at hprod
      exact (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt.tendsto.comp hprod
    have hle_B : gleasonNorm D.U₀ (η₀.val t) ≤ B * t ^ 2 := by
      refine le_of_tendsto hlim_lhs (Filter.mem_of_superset hf fun x hx ↦ ?_)
      change gleasonNorm D.U₀ ((x - γ₀).val t * (x.val t * (γ₀.val t)⁻¹)⁻¹) ≤ B * t ^ 2
      have hxnorm : oneParamNorm D.U₀ x.val ≤ D.δ / 4 := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_def] using hx
      have hneg_norm : oneParamNorm D.U₀ (γ₀.val.scale (-1)) = oneParamNorm D.U₀ γ₀.val := by
        rw [oneParamNorm_scale D.mem_nhds_U₀, abs_neg, abs_one, one_mul]
      have hsum_t : (oneParamNorm D.U₀ x.val + oneParamNorm D.U₀ (γ₀.val.scale (-1))) * |t| ≤
          D.δ / 2 := by
        rw [hneg_norm]
        have hsum : oneParamNorm D.U₀ x.val + oneParamNorm D.U₀ γ₀.val ≤ D.δ / 2 := by
          have hγ : oneParamNorm D.U₀ γ₀.val ≤ D.δ / 4 := hγ₀norm
          linarith
        calc (oneParamNorm D.U₀ x.val + oneParamNorm D.U₀ γ₀.val) * |t|
            ≤ (D.δ / 2) * 1 := mul_le_mul hsum ht1 (abs_nonneg t) (by linarith [D.δ_pos])
          _ = D.δ / 2 := mul_one _
      have hinv_eq : (γ₀.val.scale (-1)) t = (γ₀.val t)⁻¹ := by
        simp [OneParam.scale_apply, OneParam.map_neg]
      rw [sub_val, ← hinv_eq]
      have happrox := D.trotterAdd_approx x.val (γ₀.val.scale (-1)) hsum_t
      rw [hneg_norm] at happrox
      have hprod_le : oneParamNorm D.U₀ x.val * oneParamNorm D.U₀ γ₀.val ≤
          (D.δ / 4) * (D.δ / 4) :=
        mul_le_mul hxnorm hγ₀norm (oneParamNorm_nonneg D.mem_nhds_U₀ _) (le_of_lt hrpos)
      have hC_nn : 0 ≤ D.cConj ^ 2 * D.cComm :=
        mul_nonneg (sq_nonneg _) (le_of_lt D.cComm_pos)
      calc gleasonNorm D.U₀ ((D.trotterAdd x.val (γ₀.val.scale (-1))) t *
              (x.val t * (γ₀.val.scale (-1)) t)⁻¹)
          ≤ D.cConj ^ 2 * D.cComm * oneParamNorm D.U₀ x.val * oneParamNorm D.U₀ γ₀.val * t ^ 2 :=
            happrox
        _ = (D.cConj ^ 2 * D.cComm) * (oneParamNorm D.U₀ x.val * oneParamNorm D.U₀ γ₀.val) *
              t ^ 2 := by ring
        _ ≤ (D.cConj ^ 2 * D.cComm) * ((D.δ / 4) * (D.δ / 4)) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le hC_nn) (sq_nonneg t)
        _ = B * t ^ 2 := by dsimp [B]; ring
    have hsq : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
    have hmul_eps : (B + 1) * |t| ≤ ε := (le_div_iff₀' (by positivity)).mp ht_eps
    simp only [zero_val, OneParam.trivial_apply, inv_one, mul_one]
    calc gleasonNorm D.U₀ (η₀.val t) ≤ B * t ^ 2 := hle_B
      _ ≤ (B + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
      _ = ((B + 1) * |t|) * |t| := by rw [hsq]; ring
      _ ≤ ε * |t| := mul_le_mul_of_nonneg_right hmul_eps (le_of_lt htpos)
  -- Convert pointwise convergence `(x - γ₀).val 1 → 1` into norm convergence `‖x - γ₀‖ → 0`.
  have hnorm_lim : Tendsto (fun x : LieSpace D ↦ ‖x - γ₀‖) (f : Filter (LieSpace D)) (𝓝 0) := by
    have hgn_lim : Tendsto (fun x : LieSpace D ↦ gleasonNorm D.U₀ ((x - γ₀).val 1))
        (f : Filter (LieSpace D)) (𝓝 0) := by
      have h1 : Tendsto (fun x : LieSpace D ↦ (x - γ₀).val 1)
          (f : Filter (LieSpace D)) (𝓝 (1 : G)) := by
        have h : Tendsto (fun x : LieSpace D ↦ (x - γ₀).val 1)
            (f : Filter (LieSpace D)) (𝓝 (η₀.val 1)) := hη₀lim 1
        simpa [hη₀_zero] using h
      have h := (continuous_gleasonNorm D.mem_nhds_U₀ D.inv_U₀).continuousAt.tendsto.comp h1
      simpa only [Function.comp_def, gleasonNorm_one] using h
    have hscaled : Tendsto (fun x : LieSpace D ↦ (2 / D.δ) * gleasonNorm D.U₀ ((x - γ₀).val 1))
        (f : Filter (LieSpace D)) (𝓝 0) := by
      simpa using hgn_lim.const_mul (2 / D.δ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
      (Filter.mem_of_superset hf fun x hx ↦ ?_) hscaled
    have hxnorm : ‖x‖ ≤ D.δ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hsub_le : oneParamNorm D.U₀ (x - γ₀).val * |(1 : ℝ)| ≤ D.δ / 2 := by
      rw [abs_one, mul_one, ← norm_def]
      have := norm_sub_le x γ₀
      linarith
    have hlow := D.gleasonNorm_ge_mul_oneParamNorm (x - γ₀).val hsub_le
    rw [abs_one, mul_one, ← norm_def] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt D.δ_pos))
    have hcancel : (2 / D.δ) * ((D.δ / 2) * ‖x - γ₀‖) = ‖x - γ₀‖ := by
      field_simp [ne_of_gt D.δ_pos]
    change ‖x - γ₀‖ ≤ (2 / D.δ) * gleasonNorm D.U₀ ((x - γ₀).val 1)
    linarith
  rw [Metric.nhds_basis_ball.ge_iff]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hnorm_lim) ε hε
  refine hev.mono fun x hx ↦ ?_
  rw [dist_eq_norm]
  have hlt : |‖x - γ₀‖| < ε := by simpa [Real.dist_eq] using hx
  rwa [abs_of_nonneg (norm_nonneg _)] at hlt

/-- **Finite Dimensionality of the Lie Algebra of an NSS Group**: for every `D : GleasonFrame G`,
the real normed space `LieSpace D` of continuous one-parameter subgroups is finite-dimensional. -/
instance instFiniteDimensional (D : GleasonFrame G) : FiniteDimensional ℝ (LieSpace D) :=
  FiniteDimensional.of_isCompact_closedBall₀ ℝ (by linarith [D.δ_pos]) (isCompact_closedBall D)

end LieSpace

end LieSpace

end Group

