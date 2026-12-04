module

public import PaperLib.Analysis.GreedyBasis.Truncation

/-!
# Enlargement Functions, Finite-Support Reduction, and Banach Level Truncation

Develops reusable infrastructure for enlarged greedy approximation and Banach-space greedy
constants on semi-normalized Markushevich bases over `𝕜 ∈ {ℝ, ℂ}`:

1. **Enlargement functions** (`GreedyBasis.IsEnlargement`): strictly increasing maps `φ : ℕ → ℕ`
   fixing `0`, their three-way equivalence (`isEnlargement_tfae`) via monotone excess `φ m - m`
   and sub-translation inequalities `φ (n - k) ≤ m - k`, multiplicative ceiling enlargements
   `m ↦ ⌈r * m⌉₊` for `1 ≤ r`, and positive/negative witnesses.
2. **Coordinate supremum norm and finite-support reduction**
   (`GreedyBasis.MarkushevichBasis.coordSupNorm`, `exists_tendsto_finiteSupport_disjoint`):
   complete algebraic and projection API for `‖x‖_∞ = ⨆ n, ‖coord n x‖`, together with
   finite-support approximation disjoint from any prescribed finite set `F` simultaneously in
   quasi-norm and coordinate supremum norm.
3. **Banach-space extreme-point convexity and coefficient-adding**
   (`norm_add_sum_le_exists_unitSign`, `isQuasiGreedyWith_one_of_norm_le_norm_add_basis`):
   exact unit-sign extreme-point realization over `𝕜 ∈ {ℝ, ℂ}` and the finite-support
   coefficient-adding criterion for `1`-suppression quasi-greediness.
4. **Berná–Blasco–Garrigós level truncation bound and strict level sets**
   (`IsQuasiGreedyWith.norm_levelTruncation_le_of_normed`,
   `IsQuasiGreedyWith.norm_levelTruncation_le_one_of_normed`, `strictLevelSet`):
   the sharp Banach-space bound `‖T_α(x, A)‖ ≤ C * ‖x‖` for `C`-quasi-greedy bases, strict
   super-level sets `{n : ℕ | α < ‖coord n x‖}`, and concrete witnesses on `C₀(ℕ, ℝ)`.

## Main declarations

- `GreedyBasis.IsEnlargement`, `GreedyBasis.isEnlargement_tfae`,
  `GreedyBasis.isEnlargement_id`, `GreedyBasis.isEnlargement_ceilMul`,
  `GreedyBasis.ceilMul_one_le_two_iff`, `GreedyBasis.not_isEnlargement_const_zero`,
  `GreedyBasis.not_isEnlargement_succ`
- `GreedyBasis.MarkushevichBasis.coordSupNorm`,
  `GreedyBasis.MarkushevichBasis.exists_tendsto_finiteSupport_disjoint`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.one_le`
- `GreedyBasis.MarkushevichBasis.norm_add_sum_le_exists_unitSign`,
  `GreedyBasis.MarkushevichBasis.norm_add_proj_le_exists_unitSign`,
  `GreedyBasis.MarkushevichBasis.isQuasiGreedyWith_one_of_norm_le_norm_add_basis`
- `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.norm_levelTruncation_le_of_isGreedySet_normed`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.norm_levelTruncation_le_of_normed`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.norm_levelTruncation_le_one_of_normed`,
  `GreedyBasis.MarkushevichBasis.strictLevelSet`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.norm_levelTruncation_strictLevelSet_le`
- `ZeroAtInftyContinuousMap.coordSupNorm_markushevichBasis_eq_norm`,
  `ZeroAtInftyContinuousMap.markushevichBasis_levelTruncation_norm_le`
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

/-! ### Section 1: Enlargement functions -/

section Enlargement

/-- A map `φ : ℕ → ℕ` is an enlargement function if it is strictly increasing and fixes `0`. -/
def IsEnlargement (φ : ℕ → ℕ) : Prop := StrictMono φ ∧ φ 0 = 0

theorem isEnlargement_def (φ : ℕ → ℕ) : IsEnlargement φ ↔ StrictMono φ ∧ φ 0 = 0 := Iff.rfl

@[simp, grind =] theorem isEnlargement_iff (φ : ℕ → ℕ) :
    IsEnlargement φ ↔ StrictMono φ ∧ φ 0 = 0 := Iff.rfl

theorem IsEnlargement.strictMono {φ : ℕ → ℕ} (h : IsEnlargement φ) : StrictMono φ := h.1

theorem IsEnlargement.map_zero {φ : ℕ → ℕ} (h : IsEnlargement φ) : φ 0 = 0 := h.2

theorem IsEnlargement.le_apply {φ : ℕ → ℕ} (h : IsEnlargement φ) (m : ℕ) : m ≤ φ m :=
  h.1.id_le m

theorem IsEnlargement.one_le {φ : ℕ → ℕ} (h : IsEnlargement φ) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ φ m :=
  hm.trans (h.le_apply m)

/-- The excess `m ↦ φ m - m` of an enlargement function is monotone. -/
theorem IsEnlargement.monotone_sub_id {φ : ℕ → ℕ} (h : IsEnlargement φ) :
    Monotone (fun m ↦ φ m - m) :=
  monotone_nat_of_le_succ fun m ↦ by
    have hlt : φ m < φ (m + 1) := h.1 (Nat.lt_succ_self m)
    have hle : m ≤ φ m := h.le_apply m
    omega

/-- Sub-translation inequality for enlargement functions: if `k ≤ n` and `φ n ≤ m`, then
`φ (n - k) ≤ m - k`. -/
theorem IsEnlargement.sub_le_sub {φ : ℕ → ℕ} (h : IsEnlargement φ) {m n k : ℕ}
    (hkn : k ≤ n) (hnm : φ n ≤ m) : φ (n - k) ≤ m - k := by
  have h1 : φ (n - k) - (n - k) ≤ φ n - n := h.monotone_sub_id (Nat.sub_le n k)
  have h2 : n - k ≤ φ (n - k) := h.le_apply (n - k)
  have h3 : n ≤ φ n := h.le_apply n
  omega

/-- Equivalent characterizations of enlargement functions `φ : ℕ → ℕ`. -/
theorem isEnlargement_tfae (φ : ℕ → ℕ) :
    List.TFAE
      [IsEnlargement φ,
       φ 0 = 0 ∧ (∀ m, 1 ≤ m → m ≤ φ m) ∧ (∀ m n k, k ≤ n → φ n ≤ m → φ (n - k) ≤ m - k),
       ∃ γ : ℕ → ℕ, Monotone γ ∧ γ 0 = 0 ∧ ∀ m, φ m = m + γ m] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨h.map_zero, fun m _ ↦ h.le_apply m, fun _ _ _ hkn hnm ↦ h.sub_le_sub hkn hnm⟩
  tfae_have 2 → 3 := by
    rintro ⟨h0, hle, hsub⟩
    have hid : ∀ m, m ≤ φ m := fun m ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Nat.zero_le _
      · exact hle m hm
    refine ⟨fun m ↦ φ m - m, fun a b hab ↦ ?_, by simp [h0], fun m ↦ ?_⟩
    · dsimp only
      have h1 := hsub (φ b) b (b - a) (Nat.sub_le b a) le_rfl
      have h2 : b - (b - a) = a := Nat.sub_sub_self hab
      rw [h2] at h1
      have ha := hid a
      have hb := hid b
      omega
    · dsimp only; have := hid m; omega
  tfae_have 3 → 1 := by
    rintro ⟨γ, hmono, hγ0, hφ⟩
    refine ⟨fun a b hab ↦ ?_, by simp [hφ, hγ0]⟩
    have hγ := hmono hab.le
    rw [hφ a, hφ b]
    omega
  tfae_finish

/-- Positive witness: the identity map `id : ℕ → ℕ` is an enlargement function. -/
theorem isEnlargement_id : IsEnlargement id := ⟨strictMono_id, rfl⟩

/-- Multiplicative ceiling maps `m ↦ ⌈r * m⌉₊` are enlargement functions for every `r ≥ 1`. -/
theorem isEnlargement_ceilMul {r : ℝ} (hr : 1 ≤ r) :
    IsEnlargement (fun m : ℕ ↦ Nat.ceil (r * m)) := by
  refine ⟨strictMono_nat_of_lt_succ fun m ↦ ?_, by simp⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hlt : (Nat.ceil (r * (m : ℝ)) : ℝ) < r * (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hr0 (Nat.cast_nonneg m))
  have hle : r * (m : ℝ) + 1 ≤ (Nat.ceil (r * ((m + 1 : ℕ) : ℝ)) : ℝ) := by
    calc r * (m : ℝ) + 1 ≤ r * (m : ℝ) + r := by linarith
      _ = r * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.ceil (r * ((m + 1 : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
  exact Nat.cast_lt.mp (hlt.trans_le hle)

/-- Exact threshold for `⌈r * 1⌉₊ ≤ 2`: it holds if and only if `r ≤ 2`. -/
theorem ceilMul_one_le_two_iff (r : ℝ) : Nat.ceil (r * (1 : ℕ)) ≤ 2 ↔ r ≤ 2 := by
  simp [Nat.ceil_le]

/-- Negative witness: the constant zero map is not an enlargement function. -/
theorem not_isEnlargement_const_zero : ¬ IsEnlargement (fun _ : ℕ ↦ 0) := fun h ↦ by
  have hlt := h.strictMono (Nat.zero_lt_one)
  omega

/-- Negative witness: the successor map is not an enlargement function because `succ 0 ≠ 0`. -/
theorem not_isEnlargement_succ : ¬ IsEnlargement Nat.succ := fun h ↦ by
  have h0 := h.map_zero
  omega

end Enlargement

/-! ### Section 2: Coordinate supremum norm and finite-support reduction -/

namespace MarkushevichBasis

section CoordSupNorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-- The coordinate supremum norm `‖x‖_∞ = ⨆ n, ‖coord n x‖` associated to `b`. -/
noncomputable def coordSupNorm (x : X) : ℝ := ⨆ n : ℕ, ‖b.coord n x‖

theorem coordSupNorm_def (x : X) : b.coordSupNorm x = ⨆ n : ℕ, ‖b.coord n x‖ := (rfl)

/-- The range `{‖coord n x‖ : n ∈ ℕ}` is bounded above by semi-normalization. -/
theorem bddAbove_range_norm_coord (x : X) : BddAbove (Set.range fun n : ℕ ↦ ‖b.coord n x‖) := by
  obtain ⟨_, c₂, _, _, hcn⟩ := b.seminormalized
  exact ⟨c₂ * ‖x‖, by rintro _ ⟨n, rfl⟩; exact hcn n x⟩

theorem coordSupNorm_nonneg (x : X) : 0 ≤ b.coordSupNorm x :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_coord_le_coordSupNorm (x : X) (n : ℕ) : ‖b.coord n x‖ ≤ b.coordSupNorm x :=
  le_ciSup (b.bddAbove_range_norm_coord x) n

theorem coordSupNorm_le_iff {x : X} {r : ℝ} :
    b.coordSupNorm x ≤ r ↔ ∀ n : ℕ, ‖b.coord n x‖ ≤ r :=
  ⟨fun h n ↦ (b.norm_coord_le_coordSupNorm x n).trans h, fun h ↦ ciSup_le h⟩

@[simp, grind =] theorem coordSupNorm_zero : b.coordSupNorm 0 = 0 := by
  simp [coordSupNorm_def]

@[simp, grind =] theorem coordSupNorm_eq_zero_iff (x : X) : b.coordSupNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ b.total x fun n ↦ norm_le_zero_iff.mp
    ((b.norm_coord_le_coordSupNorm x n).trans_eq h), fun h ↦ h ▸ b.coordSupNorm_zero⟩

@[simp, grind =] theorem coordSupNorm_neg (x : X) : b.coordSupNorm (-x) = b.coordSupNorm x := by
  simp [coordSupNorm_def]

@[simp, grind =] theorem coordSupNorm_smul (c : 𝕜) (x : X) :
    b.coordSupNorm (c • x) = ‖c‖ * b.coordSupNorm x := by
  rw [coordSupNorm_def, coordSupNorm_def]
  simp_rw [map_smul, norm_smul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg c) (fun n ↦ ‖b.coord n x‖)).symm

theorem coordSupNorm_add_le (x y : X) :
    b.coordSupNorm (x + y) ≤ b.coordSupNorm x + b.coordSupNorm y :=
  b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [map_add]
    exact (norm_add_le _ _).trans
      (add_le_add (b.norm_coord_le_coordSupNorm x n) (b.norm_coord_le_coordSupNorm y n))

theorem coordSupNorm_le_const_mul_norm {c₂ : ℝ}
    (hcn : ∀ (n : ℕ) (y : X), ‖b.coord n y‖ ≤ c₂ * ‖y‖) (x : X) :
    b.coordSupNorm x ≤ c₂ * ‖x‖ :=
  b.coordSupNorm_le_iff.mpr fun n ↦ hcn n x

theorem coordSupNorm_proj_le (A : Finset ℕ) (x : X) :
    b.coordSupNorm (b.proj A x) ≤ b.coordSupNorm x :=
  b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [b.proj_def, b.coord_sum]
    split_ifs
    · exact b.norm_coord_le_coordSupNorm x n
    · rw [norm_zero]; exact b.coordSupNorm_nonneg x

theorem coordSupNorm_sub_proj_le (A : Finset ℕ) (x : X) :
    b.coordSupNorm (x - b.proj A x) ≤ b.coordSupNorm x :=
  b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [map_sub, b.proj_def, b.coord_sum]
    split_ifs
    · rw [sub_self, norm_zero]; exact b.coordSupNorm_nonneg x
    · rw [sub_zero]; exact b.norm_coord_le_coordSupNorm x n

theorem coordSupNorm_indicatorSum_le {ε : ℕ → 𝕜} {A : Finset ℕ} (hε : IsUnitSignOn ε A) :
    b.coordSupNorm (b.indicatorSum ε A) ≤ 1 :=
  b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [b.indicatorSum_def, b.coord_sum]
    split_ifs with hn
    · exact ((isUnitSignOn_iff ε A).mp hε n hn).le
    · rw [norm_zero]; exact zero_le_one

/-- Any quasi-greediness constant of a semi-normalized Markushevich basis satisfies `1 ≤ C`. -/
theorem IsQuasiGreedyWith.one_le {b : MarkushevichBasis 𝕜 X} {K C : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (h : b.IsQuasiGreedyWith C) : 1 ≤ C := by
  have hle := h.norm_sub_proj_le hX (b 0) (b.isGreedySet_empty (b 0))
  rw [b.proj_empty, sub_zero] at hle
  have hpos := b.norm_basis_pos 0
  nlinarith

/-- For every `α > 0`, the strict super-level set `{n : ℕ | α < ‖coord n x‖}` is finite. -/
theorem finite_strictLevelSet {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {α : ℝ} (hα : 0 < α) (x : X) : {n : ℕ | α < ‖b.coord n x‖}.Finite := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_coord_zero hX x) α hα
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt := hN n (not_lt.mp hge)
  rw [dist_zero_right] at hlt
  exact not_lt.mpr hlt.le hn

private lemma norm_sum_le_pow_mul {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {ι : Type*} (s : Finset ι) (f : ι → X) : ‖∑ i ∈ s, f i‖ ≤ K ^ s.card * ∑ i ∈ s, ‖f i‖ := by
  classical
  have hK1 : 1 ≤ K := hX.one_le
  induction s using Finset.induction_on with
  | empty => simp [hX.norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, pow_succ]
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    calc ‖f a + ∑ i ∈ s, f i‖ ≤ K * (‖f a‖ + ‖∑ i ∈ s, f i‖) := hX.norm_add_le _ _
      _ ≤ K * (K ^ s.card * ‖f a‖ + K ^ s.card * ∑ i ∈ s, ‖f i‖) := by
          gcongr; exact le_mul_of_one_le_left (hX.norm_nonneg _) (one_le_pow₀ hK1)
      _ = K ^ s.card * K * (‖f a‖ + ∑ i ∈ s, ‖f i‖) := by ring

/-- **Finite-support approximation avoiding `F`**: if `coord n x = 0` for all `n ∈ F`, then `x`
is approximated simultaneously in quasi-norm and coordinate supremum norm by finitely supported
vectors whose supports are disjoint from `F`. -/
theorem exists_tendsto_finiteSupport_disjoint {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (F : Finset ℕ) (x : X)
    (hFx : ∀ n ∈ F, b.coord n x = 0) :
    ∃ (u : ℕ → X) (S : ℕ → Finset ℕ),
      (∀ r, Disjoint (S r) F) ∧
      (∀ r, u r = ∑ n ∈ S r, b.coord n (u r) • b n) ∧
      (∀ r, ∀ n ∉ S r, b.coord n (u r) = 0) ∧
      Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun r ↦ b.coordSupNorm (u r - x)) atTop (𝓝 0) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  have hex : ∀ r : ℕ, ∃ f : ℕ →₀ 𝕜, ‖(f.sum fun i a ↦ a • b i) - x‖ < ((r : ℝ) + 1)⁻¹ := fun r ↦ by
    have hmem : x ∈ closure (Submodule.span 𝕜 (Set.range b) : Set X) := b.dense_span x
    rw [mem_closure_iff_nhds_basis (hX.nhds_hasBasis x)] at hmem
    obtain ⟨y, hy_span, hy_dist⟩ := hmem ((r : ℝ) + 1)⁻¹ (by positivity)
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
    obtain ⟨f, rfl⟩ := hy_span
    exact ⟨f, hy_dist⟩
  let f : ℕ → (ℕ →₀ 𝕜) := fun r ↦ Classical.choose (hex r)
  have hf : ∀ r : ℕ, ‖((f r).sum fun i a ↦ a • b i) - x‖ < ((r : ℝ) + 1)⁻¹ :=
    fun r ↦ Classical.choose_spec (hex r)
  let S : ℕ → Finset ℕ := fun r ↦ (f r).support \ F
  let u : ℕ → X := fun r ↦ ∑ n ∈ S r, f r n • b n
  have hu_coord : ∀ r n, b.coord n (u r) = if n ∈ S r then f r n else 0 :=
    fun r n ↦ b.coord_sum (f r) (S r) n
  have hu_eq : ∀ r, u r = ((f r).sum fun i a ↦ a • b i) - b.proj F ((f r).sum fun i a ↦ a • b i) :=
    fun r ↦ by
      rw [Finsupp.sum, b.proj_def]
      have hprojF : ∑ n ∈ F, b.coord n (∑ i ∈ (f r).support, f r i • b i) • b n =
          ∑ n ∈ (f r).support ∩ F, f r n • b n := by
        have h1 : ∀ n ∈ F, b.coord n (∑ i ∈ (f r).support, f r i • b i) • b n =
            if n ∈ (f r).support then f r n • b n else 0 := fun n _ ↦ by
          rw [b.coord_sum]; split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_comm]
      rw [hprojF]
      have hpart := Finset.sum_sdiff (s₁ := (f r).support ∩ F) (s₂ := (f r).support)
        Finset.inter_subset_left (f := fun n ↦ f r n • b n)
      have hsdiff : (f r).support \ ((f r).support ∩ F) = S r := by
        ext n; simp [S]
      rw [hsdiff] at hpart
      exact eq_sub_of_add_eq hpart
  have hprojF_x : b.proj F x = 0 := by
    rw [b.proj_def]
    exact Finset.sum_eq_zero fun n hn ↦ by rw [hFx n hn, zero_smul]
  have hK0 : 0 ≤ K := zero_le_one.trans hX.one_le
  set M : ℝ := K * (1 + K ^ F.card * (F.card * (c₂ * c₂)))
  have hnorm_le : ∀ r : ℕ, ‖u r - x‖ ≤ M * ((r : ℝ) + 1)⁻¹ := fun r ↦ by
    set y : X := (f r).sum fun i a ↦ a • b i
    have hdiff : u r - x = (y - x) + (-b.proj F (y - x)) := by
      rw [hu_eq r, b.proj_sub, hprojF_x, sub_zero]; abel
    have hproj_le : ‖b.proj F (y - x)‖ ≤ K ^ F.card * (F.card * (c₂ * c₂)) * ‖y - x‖ := by
      rw [b.proj_def]
      calc ‖∑ n ∈ F, b.coord n (y - x) • b n‖
          ≤ K ^ F.card * ∑ n ∈ F, ‖b.coord n (y - x) • b n‖ := norm_sum_le_pow_mul hX F _
        _ ≤ K ^ F.card * ∑ _n ∈ F, (c₂ * ‖y - x‖ * c₂) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (pow_nonneg hK0 _)
            rw [hX.norm_smul]
            exact mul_le_mul (hcn n (y - x)) (hbn n).2 (hX.norm_nonneg _)
              (mul_nonneg hc₂.le (hX.norm_nonneg _))
        _ = K ^ F.card * (F.card * (c₂ * c₂)) * ‖y - x‖ := by simp; ring
    have hM0 : 0 ≤ M := by positivity
    calc ‖u r - x‖ = ‖(y - x) + (-b.proj F (y - x))‖ := by rw [hdiff]
      _ ≤ K * (‖y - x‖ + ‖-b.proj F (y - x)‖) := hX.norm_add_le _ _
      _ = K * (‖y - x‖ + ‖b.proj F (y - x)‖) := by rw [hX.norm_neg]
      _ ≤ K * (‖y - x‖ + K ^ F.card * (F.card * (c₂ * c₂)) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hproj_le _) hK0
      _ = M * ‖y - x‖ := by dsimp only [M]; ring
      _ ≤ M * ((r : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left (hf r).le hM0
  have hinv_tend : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun r ↦ by rw [one_div]
  have hnorm_tend : Tendsto (fun r ↦ ‖u r - x‖) atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ hX.norm_nonneg _) hnorm_le
      (by simpa only [mul_zero] using hinv_tend.const_mul M)
  have hu_tend : Tendsto u atTop (𝓝 x) :=
    (hX.tendsto_iff_norm_sub_tendsto).mpr hnorm_tend
  have hsup_tend : Tendsto (fun r ↦ b.coordSupNorm (u r - x)) atTop (𝓝 0) :=
    squeeze_zero (fun r ↦ b.coordSupNorm_nonneg _)
      (fun r ↦ b.coordSupNorm_le_const_mul_norm hcn (u r - x))
      (by simpa only [mul_zero] using hnorm_tend.const_mul c₂)
  refine ⟨u, S, fun _ ↦ Finset.sdiff_disjoint, fun r ↦ ?_, fun r n hn ↦ ?_, hu_tend, hsup_tend⟩
  · exact Finset.sum_congr rfl fun n hn ↦ by rw [hu_coord r n, ite_eq_left hn]
  · rw [hu_coord r n, ite_eq_right hn]

end CoordSupNorm

/-! ### Section 3: Banach-space convexity and coefficient-adding -/

section BanachConvexity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : MarkushevichBasis 𝕜 X)

private lemma norm_add_smul_le_exists_unitSign (z v : X) {α : ℝ} (hα : 0 ≤ α)
    {c : 𝕜} (hc : ‖c‖ ≤ α) :
    ∃ δ : 𝕜, ‖δ‖ = 1 ∧ ‖z + c • v‖ ≤ ‖z + (α : 𝕜) • (δ • v)‖ := by
  by_cases hα0 : α = 0
  · subst hα0
    have hc0 : c = 0 := norm_le_zero_iff.mp hc
    exact ⟨1, norm_one, by simp [hc0]⟩
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    let u : 𝕜 := unitSign c
    have hu : ‖u‖ = 1 := norm_unitSign c
    set t : ℝ := (α + ‖c‖) / (2 * α)
    have ht0 : 0 ≤ t := div_nonneg (add_nonneg hα (norm_nonneg c)) (by positivity)
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : z + c • v =
        (t : 𝕜) • (z + (α : 𝕜) • (u • v)) + ((1 - t : ℝ) : 𝕜) • (z + (α : 𝕜) • ((-u) • v)) := by
      have hsc1 : (t : 𝕜) + ((1 - t : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one]
      have hsc2 : ((t : 𝕜) - ((1 - t : ℝ) : 𝕜)) * (α : 𝕜) = (‖c‖ : 𝕜) := by
        rw [← RCLike.ofReal_sub, ← RCLike.ofReal_mul]
        congr 1; dsimp only [t]; field_simp [hαpos.ne']; ring
      have hcu : c = (‖c‖ : 𝕜) * u := (norm_mul_unitSign c).symm
      simp only [smul_add, smul_smul, neg_smul, smul_neg, ← mul_assoc]
      rw [show (t : 𝕜) • z + ((t : 𝕜) * (α : 𝕜) * u) • v +
            (((1 - t : ℝ) : 𝕜) • z + -((((1 - t : ℝ) : 𝕜) * (α : 𝕜) * u) • v)) =
          ((t : 𝕜) + ((1 - t : ℝ) : 𝕜)) • z +
            (((t : 𝕜) - ((1 - t : ℝ) : 𝕜)) * (α : 𝕜) * u) • v by
          rw [add_smul, sub_mul, sub_mul, sub_smul]; abel,
        hsc1, one_smul, hsc2, ← hcu]
    have htri : ‖z + c • v‖ ≤
        t * ‖z + (α : 𝕜) • (u • v)‖ + (1 - t) * ‖z + (α : 𝕜) • ((-u) • v)‖ := by
      rw [hcomb]
      calc ‖(t : 𝕜) • (z + (α : 𝕜) • (u • v)) +
              ((1 - t : ℝ) : 𝕜) • (z + (α : 𝕜) • ((-u) • v))‖
          ≤ ‖(t : 𝕜) • (z + (α : 𝕜) • (u • v))‖ +
              ‖((1 - t : ℝ) : 𝕜) • (z + (α : 𝕜) • ((-u) • v))‖ := norm_add_le _ _
        _ = t * ‖z + (α : 𝕜) • (u • v)‖ + (1 - t) * ‖z + (α : 𝕜) • ((-u) • v)‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg ht0, abs_of_nonneg h1t]
    rcases le_total ‖z + (α : 𝕜) • (u • v)‖ ‖z + (α : 𝕜) • ((-u) • v)‖ with hle | hle
    · refine ⟨-u, by simp [hu], htri.trans ?_⟩
      nlinarith
    · refine ⟨u, hu, htri.trans ?_⟩
      nlinarith

/-- **Extreme-point unit-sign convexity**: in a normed space over `𝕜 ∈ {ℝ, ℂ}`, any finite
linear combination `y + ∑ n ∈ A, c n • b n` with `‖c n‖ ≤ α` has norm dominated by
`‖y + α • 1_{ε A}‖` for some unit sign `ε` on `A`. -/
theorem norm_add_sum_le_exists_unitSign (y : X) {α : ℝ} (hα : 0 ≤ α) (A : Finset ℕ)
    (c : ℕ → 𝕜) (hc : ∀ n ∈ A, ‖c n‖ ≤ α) :
    ∃ ε : ℕ → 𝕜, IsUnitSignOn ε A ∧
      ‖y + ∑ n ∈ A, c n • b n‖ ≤ ‖y + (α : 𝕜) • b.indicatorSum ε A‖ := by
  classical
  induction A using Finset.induction_on generalizing y with
  | empty =>
    exact ⟨fun _ ↦ 1, isUnitSign_const_one.isUnitSignOn ∅, by simp⟩
  | insert a s ha ih =>
    have hca : ‖c a‖ ≤ α := hc a (Finset.mem_insert_self a s)
    have hcs : ∀ n ∈ s, ‖c n‖ ≤ α := fun n hn ↦ hc n (Finset.mem_insert_of_mem hn)
    obtain ⟨δ, hδ, hstep⟩ := norm_add_smul_le_exists_unitSign
      (y + ∑ n ∈ s, c n • b n) (b a) hα hca
    obtain ⟨ε₀, hε₀, hih⟩ := ih (y + (α : 𝕜) • (δ • b a)) hcs
    let ε : ℕ → 𝕜 := fun n ↦ if n = a then δ else ε₀ n
    have hε : IsUnitSignOn ε (insert a s) := (isUnitSignOn_iff ε (insert a s)).mpr fun n hn ↦ by
      rcases Finset.mem_insert.mp hn with rfl | hns
      · simp [ε, hδ]
      · have hne : n ≠ a := fun heq ↦ ha (heq ▸ hns)
        simp [ε, hne, (isUnitSignOn_iff ε₀ s).mp hε₀ n hns]
    have hind : b.indicatorSum ε (insert a s) = δ • b a + b.indicatorSum ε₀ s := by
      rw [b.indicatorSum_def, Finset.sum_insert ha, b.indicatorSum_def]
      congr 1
      · simp [ε]
      · refine Finset.sum_congr rfl fun n hns ↦ ?_
        have hne : n ≠ a := fun heq ↦ ha (heq ▸ hns)
        simp [ε, hne]
    refine ⟨ε, hε, ?_⟩
    calc ‖y + ∑ n ∈ insert a s, c n • b n‖
        = ‖(y + ∑ n ∈ s, c n • b n) + c a • b a‖ := by rw [Finset.sum_insert ha]; abel_nf
      _ ≤ ‖(y + ∑ n ∈ s, c n • b n) + (α : 𝕜) • (δ • b a)‖ := hstep
      _ = ‖(y + (α : 𝕜) • (δ • b a)) + ∑ n ∈ s, c n • b n‖ := by abel_nf
      _ ≤ ‖(y + (α : 𝕜) • (δ • b a)) + (α : 𝕜) • b.indicatorSum ε₀ s‖ := hih
      _ = ‖y + (α : 𝕜) • b.indicatorSum ε (insert a s)‖ := by rw [hind, smul_add, add_assoc]

/-- Projection specialization of `norm_add_sum_le_exists_unitSign`. -/
theorem norm_add_proj_le_exists_unitSign (y x : X) {α : ℝ} (hα : 0 ≤ α) (A : Finset ℕ)
    (hc : ∀ n ∈ A, ‖b.coord n x‖ ≤ α) :
    ∃ ε : ℕ → 𝕜, IsUnitSignOn ε A ∧
      ‖y + b.proj A x‖ ≤ ‖y + (α : 𝕜) • b.indicatorSum ε A‖ := by
  rw [b.proj_def]
  exact b.norm_add_sum_le_exists_unitSign y hα A (fun n ↦ b.coord n x) hc

/-- **Coefficient-adding criterion for `1`-suppression quasi-greediness**: if adding any fresh
basis vector `b j` (`j ∉ supp(x)`) to any finitely supported vector `x` with `‖x‖_∞ ≤ 1`
never decreases the norm, then `b` is `1`-quasi-greedy. -/
theorem isQuasiGreedyWith_one_of_norm_le_norm_add_basis
    (hadd : ∀ (x : X) (j : ℕ), b.coordSupNorm x ≤ 1 → (b.support x).Finite →
      j ∉ b.support x → ‖x‖ ≤ ‖x + b j‖) :
    b.IsQuasiGreedyWith 1 := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hadd_smul : ∀ (y : X) (j : ℕ) (c : 𝕜),
      b.coordSupNorm y ≤ ‖c‖ → (b.support y).Finite → j ∉ b.support y →
        ‖y‖ ≤ ‖y + c • b j‖ := fun y j c hyc hfin hj ↦ by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hsup : b.coordSupNorm (c⁻¹ • y) ≤ 1 := by
        rw [b.coordSupNorm_smul, norm_inv]
        exact (inv_mul_le_iff₀ hcpos).mpr (by simpa only [mul_one] using hyc)
      have hfin' : (b.support (c⁻¹ • y)).Finite := hfin.subset fun n hn ↦ by
        rw [b.mem_support, map_smul, smul_eq_mul] at hn
        exact b.mem_support.mpr (right_ne_zero_of_mul hn)
      have hj' : j ∉ b.support (c⁻¹ • y) := fun h ↦ by
        rw [b.mem_support, map_smul, smul_eq_mul] at h
        exact hj (b.mem_support.mpr (right_ne_zero_of_mul h))
      have hstep := hadd (c⁻¹ • y) j hsup hfin' hj'
      have hmul := mul_le_mul_of_nonneg_left hstep hcpos.le
      rw [← norm_smul, ← norm_smul, smul_add, smul_inv_smul₀ hc0] at hmul
      exact hmul
  have hfin_greedy : ∀ (A : Finset ℕ) (y : X), (b.support y).Finite → b.IsGreedySet y A →
      ‖y - b.proj A y‖ ≤ ‖y‖ := fun A ↦ by
    induction A using Finset.strongInduction with
    | H A ih =>
      intro y hfin hAg
      by_cases hAne : A.Nonempty
      · obtain ⟨j, hjA, hjmax⟩ := Finset.exists_max_image A (fun n ↦ ‖b.coord n y‖) hAne
        let A' : Finset ℕ := A.erase j
        let y' : X := y - b.coord j y • b j
        have hcoord_y' : ∀ n, b.coord n y' = if n = j then 0 else b.coord n y := fun n ↦ by
          rw [map_sub, map_smul, smul_eq_mul, b.biorthogonal]
          split_ifs with hnj
          · subst hnj; simp
          · simp
        have hfin' : (b.support y').Finite := hfin.subset fun n hn ↦ by
          rw [b.mem_support, hcoord_y'] at hn
          split_ifs at hn with hnj
          · exact False.elim (hn rfl)
          · exact b.mem_support.mpr hn
        have hAg' : b.IsGreedySet y' A' := (b.isGreedySet_iff y' A').mpr fun n hn k hk ↦ by
          have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
          have hnA : n ∈ A := (Finset.mem_erase.mp hn).2
          rw [hcoord_y' n, ite_eq_right hnj, hcoord_y' k]
          split_ifs with hkj
          · rw [norm_zero]; exact norm_nonneg _
          · have hkA : k ∉ A := fun hkA ↦ hk (Finset.mem_erase.mpr ⟨hkj, hkA⟩)
            exact (b.isGreedySet_iff y A).mp hAg n hnA k hkA
        have hsub_eq : y' - b.proj A' y' = y - b.proj A y := by
          have hprojA' : b.proj A' y' = b.proj A' y := by
            rw [b.proj_def, b.proj_def]
            exact Finset.sum_congr rfl fun n hn ↦ by
              rw [hcoord_y' n, ite_eq_right (Finset.mem_erase.mp hn).1]
          have hprojA : b.proj A y = b.coord j y • b j + b.proj A' y := by
            rw [b.proj_def, b.proj_def, ← Finset.add_sum_erase A _ hjA]
          rw [hprojA', hprojA]; dsimp only [y']; abel
        have hih := ih A' (Finset.erase_ssubset hjA) y' hfin' hAg'
        rw [hsub_eq] at hih
        have hsup' : b.coordSupNorm y' ≤ ‖b.coord j y‖ := b.coordSupNorm_le_iff.mpr fun n ↦ by
          rw [hcoord_y' n]; split_ifs with hnj
          · rw [norm_zero]; exact norm_nonneg _
          · by_cases hnA : n ∈ A
            · exact hjmax n hnA
            · exact (b.isGreedySet_iff y A).mp hAg j hjA n hnA
        have hjnot : j ∉ b.support y' := by
          rw [b.mem_support, hcoord_y' j, ite_eq_left rfl]; exact not_not.mpr rfl
        have hstep := hadd_smul y' j (b.coord j y) hsup' hfin' hjnot
        have hy_eq : y' + b.coord j y • b j = y := sub_add_cancel _ _
        rw [hy_eq] at hstep
        exact hih.trans hstep
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.proj_empty, sub_zero]
  have hgen : ∀ (x : X) (A : Finset ℕ), b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ ‖x‖ := by
    intro x A hAg
    set z : X := x - b.proj A x
    by_cases hM0 : b.coordSupNorm z = 0
    · rw [(b.coordSupNorm_eq_zero_iff z).mp hM0, norm_zero]; exact norm_nonneg x
    · have hMpos : 0 < b.coordSupNorm z :=
        lt_of_le_of_ne (b.coordSupNorm_nonneg z) (Ne.symm hM0)
      have hAz : ∀ n ∈ A, b.coord n z = 0 := fun n hn ↦ by
        rw [map_sub, b.proj_def, b.coord_sum, ite_eq_left hn, sub_self]
      obtain ⟨u, S, hdisj, hu_sum, hu_out, hu_tend, hsup_tend⟩ :=
        b.exists_tendsto_finiteSupport_disjoint hX A z hAz
      let δ : ℕ → ℝ := fun r ↦ b.coordSupNorm (u r - z)
      let t : ℕ → ℝ := fun r ↦ b.coordSupNorm z / (b.coordSupNorm z + δ r)
      have ht_tend : Tendsto t atTop (𝓝 1) := by
        have hden : Tendsto (fun r ↦ b.coordSupNorm z + δ r) atTop (𝓝 (b.coordSupNorm z)) := by
          simpa only [add_zero] using tendsto_const_nhds.add hsup_tend
        simpa only [div_self hMpos.ne'] using
          ((tendsto_const_nhds (x := b.coordSupNorm z)).div hden hMpos.ne').congr (f₂ := t)
            fun _ ↦ rfl
      have hstep : ∀ r : ℕ, ‖(t r : 𝕜) • u r‖ ≤ ‖(t r : 𝕜) • u r + b.proj A x‖ := fun r ↦ by
        let y : X := (t r : 𝕜) • u r + b.proj A x
        have hden_pos : 0 < b.coordSupNorm z + δ r :=
          add_pos_of_pos_of_nonneg hMpos (b.coordSupNorm_nonneg _)
        have ht_nn : 0 ≤ t r := div_nonneg hMpos.le hden_pos.le
        have hfin_y : (b.support y).Finite := (S r ∪ A).finite_toSet.subset fun n hn ↦ by
          rw [Finset.mem_coe, Finset.mem_union]
          by_contra hnot; push Not at hnot
          rw [b.mem_support] at hn; apply hn
          rw [map_add, map_smul, hu_out r n hnot.1, smul_zero, zero_add, b.proj_def,
            b.coord_sum, ite_eq_right hnot.2]
        have hcoord_y : ∀ n, b.coord n y =
            if n ∈ A then b.coord n x else (t r : 𝕜) * b.coord n (u r) := fun n ↦ by
          rw [map_add, map_smul, smul_eq_mul, b.proj_def, b.coord_sum]
          split_ifs with hnA
          · have hnS : n ∉ S r := Finset.disjoint_right.mp (hdisj r) hnA
            rw [hu_out r n hnS, mul_zero, zero_add]
          · rw [add_zero]
        have hM_le : ∀ n ∈ A, b.coordSupNorm z ≤ ‖b.coord n x‖ := fun n hnA ↦
          b.coordSupNorm_le_iff.mpr fun k ↦ by
            rw [map_sub, b.proj_def, b.coord_sum]; split_ifs with hkA
            · rw [sub_self, norm_zero]; exact norm_nonneg _
            · rw [sub_zero]; exact (b.isGreedySet_iff x A).mp hAg n hnA k hkA
        have hAg_y : b.IsGreedySet y A := (b.isGreedySet_iff y A).mpr fun n hnA k hkA ↦ by
          rw [hcoord_y n, ite_eq_left hnA, hcoord_y k, ite_eq_right hkA, norm_mul,
            RCLike.norm_ofReal, abs_of_nonneg ht_nn]
          have hku : ‖b.coord k (u r)‖ ≤ b.coordSupNorm z + δ r := by
            have heq : b.coord k (u r) = b.coord k z + b.coord k (u r - z) := by
              rw [← map_add, add_sub_cancel]
            rw [heq]
            exact (norm_add_le _ _).trans
              (add_le_add (b.norm_coord_le_coordSupNorm z k)
                (b.norm_coord_le_coordSupNorm (u r - z) k))
          calc t r * ‖b.coord k (u r)‖
              ≤ t r * (b.coordSupNorm z + δ r) := mul_le_mul_of_nonneg_left hku ht_nn
            _ = b.coordSupNorm z := div_mul_cancel₀ _ hden_pos.ne'
            _ ≤ ‖b.coord n x‖ := hM_le n hnA
        have hsub_y : y - b.proj A y = (t r : 𝕜) • u r := by
          have hproj_y : b.proj A y = b.proj A x := by
            rw [b.proj_def, b.proj_def]
            exact Finset.sum_congr rfl fun n hnA ↦ by rw [hcoord_y n, ite_eq_left hnA]
          rw [hproj_y]; dsimp only [y]; abel
        have hbound := hfin_greedy A y hfin_y hAg_y
        rwa [hsub_y] at hbound
      have ht_cast : Tendsto (fun r ↦ (t r : 𝕜)) atTop (𝓝 (1 : 𝕜)) := by
        simpa only [Function.comp_def, RCLike.ofReal_one] using
          (RCLike.continuous_ofReal.tendsto 1).comp ht_tend
      have htu_tend : Tendsto (fun r ↦ (t r : 𝕜) • u r) atTop (𝓝 z) := by
        simpa only [one_smul] using ht_cast.smul hu_tend
      have hlhs : Tendsto (fun r ↦ ‖(t r : 𝕜) • u r‖) atTop (𝓝 ‖z‖) := htu_tend.norm
      have hrhs : Tendsto (fun r ↦ ‖(t r : 𝕜) • u r + b.proj A x‖) atTop (𝓝 ‖x‖) := by
        simpa only [z, sub_add_cancel] using (htu_tend.add_const (b.proj A x)).norm
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
  rw [b.isQuasiGreedyWith_iff]
  refine ⟨one_pos, fun m x ↦ ?_⟩
  rw [one_mul, b.gammaError_def]
  obtain ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX m x
  exact csSup_le ⟨‖x - b.proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, _, hAg, hr⟩ ↦
    hr ▸ hgen x A hAg

end BanachConvexity

/-! ### Section 4: Berná–Blasco–Garrigós Banach level truncation bound and strict level sets -/

section BanachLevelTruncation

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : MarkushevichBasis 𝕜 X)

/-- **Berná–Blasco–Garrigós Banach level truncation bound (greedy-set form)**: for any
`C`-quasi-greedy basis in a normed space, `0 ≤ α`, `x : X`, and greedy set `A` of `x` with
`α ≤ ‖coord n x‖` on `A`, we have `‖T_α(x, A)‖ ≤ C * ‖x‖`. -/
theorem IsQuasiGreedyWith.norm_levelTruncation_le_of_isGreedySet_normed
    {b : MarkushevichBasis 𝕜 X} {C α : ℝ} (h : b.IsQuasiGreedyWith C) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hA : b.IsGreedySet x A) (hαA : ∀ n ∈ A, α ≤ ‖b.coord n x‖) :
    ‖b.levelTruncation α x A‖ ≤ C * ‖x‖ := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hC1 : 1 ≤ C := h.one_le hX
  induction A using Finset.strongInduction generalizing α with
  | H A ih =>
    by_cases hAne : A.Nonempty
    · by_cases hα0 : α = 0
      · subst hα0
        have heq : b.levelTruncation 0 x A = x - b.proj A x := by
          rw [b.levelTruncation_def, RCLike.ofReal_zero, zero_smul, zero_add]
        rw [heq]
        exact h.norm_sub_proj_le hX x hA
      · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        obtain ⟨a, haA, hamin⟩ := Finset.exists_min_image A (fun n ↦ ‖b.coord n x‖) hAne
        set m : ℝ := ‖b.coord a x‖
        have hαm : α ≤ m := hαA a haA
        have hmpos : 0 < m := hαpos.trans_le hαm
        let A' : Finset ℕ := A.erase a
        have hA'g : b.IsGreedySet x A' := (b.isGreedySet_iff x A').mpr fun n hn k hk ↦ by
          have hnA : n ∈ A := (Finset.mem_erase.mp hn).2
          by_cases hka : k = a
          · subst hka; exact hamin n hnA
          · have hkA : k ∉ A := fun hkA ↦ hk (Finset.mem_erase.mpr ⟨hka, hkA⟩)
            exact (b.isGreedySet_iff x A).mp hA n hnA k hkA
        have hmA' : ∀ n ∈ A', m ≤ ‖b.coord n x‖ :=
          fun n hn ↦ hamin n (Finset.mem_erase.mp hn).2
        have hTm_eq : b.levelTruncation m x A = b.levelTruncation m x A' := by
          refine sub_eq_zero.mp (b.total _ fun i ↦ ?_)
          rw [map_sub, b.coord_levelTruncation, b.coord_levelTruncation]
          by_cases hia : i = a
          · rw [hia, ite_eq_left haA, ite_eq_right (Finset.notMem_erase a A),
              show (m : 𝕜) = ((‖b.coord a x‖ : ℝ) : 𝕜) from rfl, norm_mul_unitSign, sub_self]
          · have hiff : i ∈ A' ↔ i ∈ A := by simp [A', hia]
            simp [hiff]
        set θ : ℝ := α / m
        have hθ0 : 0 ≤ θ := div_nonneg hα hmpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hmpos).mpr hαm
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
        have hcomb : b.levelTruncation α x A =
            (θ : 𝕜) • b.levelTruncation m x A + ((1 - θ : ℝ) : 𝕜) • (x - b.proj A x) := by
          refine sub_eq_zero.mp (b.total _ fun i ↦ ?_)
          rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            b.coord_levelTruncation, b.coord_levelTruncation, map_sub, b.proj_def, b.coord_sum]
          by_cases hiA : i ∈ A
          · rw [ite_eq_left hiA, ite_eq_left hiA, ite_eq_left hiA, sub_self, mul_zero, add_zero,
              ← mul_assoc, ← RCLike.ofReal_mul, show θ * m = α from div_mul_cancel₀ α hmpos.ne',
              sub_self]
          · rw [ite_eq_right hiA, ite_eq_right hiA, ite_eq_right hiA, sub_zero, ← add_mul,
              ← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one, one_mul, sub_self]
        have hTm_le : ‖b.levelTruncation m x A‖ ≤ C * ‖x‖ := by
          rw [hTm_eq]
          exact ih A' (Finset.erase_ssubset haA) hmpos.le hA'g hmA'
        have hsub_le : ‖x - b.proj A x‖ ≤ C * ‖x‖ := h.norm_sub_proj_le hX x hA
        calc ‖b.levelTruncation α x A‖
            = ‖(θ : 𝕜) • b.levelTruncation m x A + ((1 - θ : ℝ) : 𝕜) • (x - b.proj A x)‖ := by
              rw [hcomb]
          _ ≤ ‖(θ : 𝕜) • b.levelTruncation m x A‖ + ‖((1 - θ : ℝ) : 𝕜) • (x - b.proj A x)‖ :=
              norm_add_le _ _
          _ = θ * ‖b.levelTruncation m x A‖ + (1 - θ) * ‖x - b.proj A x‖ := by
              rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                abs_of_nonneg hθ0, abs_of_nonneg h1θ]
          _ ≤ θ * (C * ‖x‖) + (1 - θ) * (C * ‖x‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hTm_le hθ0)
                (mul_le_mul_of_nonneg_left hsub_le h1θ)
          _ = C * ‖x‖ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.levelTruncation_empty]
      exact le_mul_of_one_le_left (norm_nonneg x) hC1

/-- **Berná–Blasco–Garrigós Banach level truncation bound**: if `b` is `C`-quasi-greedy in a
normed space, `0 ≤ α`, `x : X`, and `A : Finset ℕ` satisfies `α ≤ ‖coord n x‖` for `n ∈ A` and
`‖coord k x‖ ≤ α` for `k ∉ A`, then `‖T_α(x, A)‖ ≤ C * ‖x‖`. -/
theorem IsQuasiGreedyWith.norm_levelTruncation_le_of_normed
    {b : MarkushevichBasis 𝕜 X} {C α : ℝ} (h : b.IsQuasiGreedyWith C) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hge : ∀ n ∈ A, α ≤ ‖b.coord n x‖)
    (hle : ∀ k ∉ A, ‖b.coord k x‖ ≤ α) :
    ‖b.levelTruncation α x A‖ ≤ C * ‖x‖ :=
  h.norm_levelTruncation_le_of_isGreedySet_normed hα x
    ((b.isGreedySet_iff x A).mpr fun n hn k hk ↦ (hle k hk).trans (hge n hn)) hge

/-- Sharp `C = 1` specialization of `norm_levelTruncation_le_of_normed`. -/
theorem IsQuasiGreedyWith.norm_levelTruncation_le_one_of_normed
    {b : MarkushevichBasis 𝕜 X} {α : ℝ} (h : b.IsQuasiGreedyWith 1) (hα : 0 ≤ α)
    (x : X) {A : Finset ℕ} (hge : ∀ n ∈ A, α ≤ ‖b.coord n x‖)
    (hle : ∀ k ∉ A, ‖b.coord k x‖ ≤ α) :
    ‖b.levelTruncation α x A‖ ≤ ‖x‖ := by
  simpa only [one_mul] using h.norm_levelTruncation_le_of_normed hα x hge hle

/-- The finite strict super-level set `{n : ℕ | α < ‖coord n x‖}` for `α > 0`. -/
noncomputable def strictLevelSet (α : ℝ) (hα : 0 < α) (x : X) : Finset ℕ :=
  (b.finite_strictLevelSet (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) hα x).toFinset

@[simp, grind =] theorem mem_strictLevelSet_iff {α : ℝ} (hα : 0 < α) (x : X) (n : ℕ) :
    n ∈ b.strictLevelSet α hα x ↔ α < ‖b.coord n x‖ :=
  Set.Finite.mem_toFinset _

theorem strictLevelSet_isGreedySet {α : ℝ} (hα : 0 < α) (x : X) :
    b.IsGreedySet x (b.strictLevelSet α hα x) :=
  (b.isGreedySet_iff x _).mpr fun n hn k hk ↦
    (not_lt.mp ((b.mem_strictLevelSet_iff hα x k).not.mp hk)).trans
      ((b.mem_strictLevelSet_iff hα x n).mp hn).le

theorem IsQuasiGreedyWith.norm_levelTruncation_strictLevelSet_le
    {b : MarkushevichBasis 𝕜 X} {C α : ℝ} (h : b.IsQuasiGreedyWith C) (hα : 0 < α) (x : X) :
    ‖b.levelTruncation α x (b.strictLevelSet α hα x)‖ ≤ C * ‖x‖ :=
  h.norm_levelTruncation_le_of_normed hα.le x
    (fun n hn ↦ ((b.mem_strictLevelSet_iff hα x n).mp hn).le)
    (fun k hk ↦ not_lt.mp ((b.mem_strictLevelSet_iff hα x k).not.mp hk))

end BanachLevelTruncation

end MarkushevichBasis

end GreedyBasis

/-! ### Section 5: Concrete witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- Concrete witness: on `C₀(ℕ, ℝ)`, the coordinate supremum norm equals the sup-norm `‖x‖`. -/
theorem coordSupNorm_markushevichBasis_eq_norm (x : C₀(ℕ, ℝ)) :
    markushevichBasis.coordSupNorm x = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · exact markushevichBasis.coordSupNorm_le_iff.mpr fun n ↦ by simpa using norm_coe_le_norm x n
  · exact (norm_le (markushevichBasis.coordSupNorm_nonneg x)).2 fun n ↦ by
      simpa using markushevichBasis.norm_coord_le_coordSupNorm x n

/-- Concrete witness: on `C₀(ℕ, ℝ)`, level-`α` truncation is `1`-bounded on every level set. -/
theorem markushevichBasis_levelTruncation_norm_le {α : ℝ} (hα : 0 ≤ α) (x : C₀(ℕ, ℝ))
    {A : Finset ℕ} (hge : ∀ n ∈ A, α ≤ ‖markushevichBasis.coord n x‖)
    (hle : ∀ k ∉ A, ‖markushevichBasis.coord k x‖ ≤ α) :
    ‖markushevichBasis.levelTruncation α x A‖ ≤ ‖x‖ :=
  (markushevichBasis_isGreedyWith_one.isQuasiGreedyWith
    (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))).norm_levelTruncation_le_one_of_normed
    hα x hge hle

end ZeroAtInftyContinuousMap
