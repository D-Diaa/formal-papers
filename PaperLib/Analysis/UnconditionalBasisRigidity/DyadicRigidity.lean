module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicPelczynski

import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicDiagonal
import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicMaximal
import Mathlib.Combinatorics.Hall.Basic

/-!
# Kalton–Lerner–Wojtaszczyk Unconditional Basis Rigidity for `dyadicSquareNorm`

This module completes Pillar B: any quasi-normed space `X` over `𝕜 ∈ {ℝ, ℂ}` possessing a
quasi-unconditional basis quasi-equivalent to `dyadicSquareNorm p` (`0 < p < 1`, `1 ≤ d`) satisfies
`NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 X`.
-/

public section

open Filter Finset Function Topology
open scoped ENNReal lp

namespace PolydiscHardy

section MainRigidity

/-- **Dyadic square-function UTAP rigidity (Pillar B)**: if a quasi-normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` has a quasi-unconditional basis `(u, eu)` indexed by `e : DyadicRect d ≃ ℕ` that is
quasi-equivalent to `dyadicSquareNorm p` (`0 < p < 1`, `1 ≤ d`), then every seminormalized
quasi-unconditional basis `(x, ex)` of `X` is permutatively equivalent to `u`. -/
theorem exists_perm_equiv_of_dyadicSquareEquiv {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (e : DyadicRect d ≃ ℕ)
    (hu_eq : ∃ c_u > (0 : ℝ), ∃ C_u > (0 : ℝ), ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖ ∧
      ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖))
    {x : ℕ → X} {ex : ℕ → (X →L[𝕜] 𝕜)}
    (hx : NormedSpace.IsSeminormalizedQuasiUnconditionalBasis x ex) :
    ∃ π : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 u (x ∘ π) := by
  classical
  obtain ⟨c_u, hcu, C_u, hCu, hu_bnd⟩ := hu_eq
  obtain ⟨hu_bio, hu_sum, K_u, hKu1, hu_mult⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff u eu).mp hu
  obtain ⟨hx_bas, hx_semi⟩ :=
    (NormedSpace.isSeminormalizedQuasiUnconditionalBasis_iff x ex).mp hx
  obtain ⟨hx_bio, hx_sum, K_x, hKx1, hx_mult⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff x ex).mp hx_bas
  obtain ⟨c_x, hcx, C_x, hx_norm⟩ := NormedSpace.isQuasiSeminormalizedSeq_iff.mp hx_semi
  have hCx : 0 < C_x := lt_of_lt_of_le hcx ((hx_norm 0).1.trans (hx_norm 0).2)
  have hKu : 0 < K_u := zero_lt_one.trans_le hKu1
  have hKx : 0 < K_x := zero_lt_one.trans_le hKx1
  have hp2 : p < 2 := by linarith
  have hKX : 0 < KX := zero_lt_one.trans_le hX.one_le
  -- Uniform norm bounds on u (e R)
  have hu_norm : ∀ R : DyadicRect d, c_u ≤ ‖u (e R)‖ ∧ ‖u (e R)‖ ≤ C_u := fun R ↦ by
    have h1 := hu_bnd {R} (fun _ ↦ 1)
    have hsq : dyadicSquareNorm p {R} (fun _ ↦ (1 : ℝ)) = 1 := by
      have hp1' := dyadicSquarePow_singleton hp R (fun _ ↦ (1 : ℝ))
      rw [abs_one, Real.one_rpow, ← dyadicSquareNorm_rpow hp] at hp1'
      have h3 := congrArg (fun t : ℝ ↦ t ^ (1 / p)) hp1'
      rwa [← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _), mul_one_div_cancel hp.ne',
        Real.rpow_one, Real.one_rpow] at h3
    simpa [hsq] using h1
  have hu_low_n : ∀ n : ℕ, c_u ≤ ‖u n‖ := fun n ↦ by
    have := (hu_norm (e.symm n)).1; rwa [e.apply_symm_apply] at this
  let M_a : ℝ := (K_u / c_u) * C_x
  let M_b : ℝ := (K_x / c_x) * C_u
  have hMa : 0 < M_a := by dsimp [M_a]; positivity
  have hMb : 0 < M_b := by dsimp [M_b]; positivity
  have ha_le : ∀ n R, ‖eu (e R) (x n)‖ ≤ M_a := fun n R ↦
    (coord_norm_le_of_basis hX hcu hu_low_n hu_mult (x n) (e R)).trans
      (mul_le_mul_of_nonneg_left (hx_norm n).2 (by positivity))
  have hb_le : ∀ n R, ‖ex n (u (e R))‖ ≤ M_b := fun n R ↦
    (coord_norm_le_of_basis hX hcx (fun m ↦ (hx_norm m).1) hx_mult (u (e R)) n).trans
      (mul_le_mul_of_nonneg_left (hu_norm R).2 (by positivity))
  -- Step U2: Grothendieck column ℓ^1 bound
  obtain ⟨C_G, hCG, hcol1⟩ := grothendieck_column_lp_one_bound hX hp hp1 hu e hcu hCu hu_bnd hx
  -- Step U4a: Row ℓ^q bound for q = (p + 1) / 2 ∈ (p, 1) and extraction of σ, ι
  let q : ℝ := (p + 1) / 2
  have hpq : p < q := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_trans hp hpq
  have hq1 : q < 1 := by dsimp [q]; linarith
  let C_row : ℝ := (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
    ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) * (K_u / c_u) ^ q
  have hCrow : 0 < C_row := by
    have h1 : (2 : ℝ) ^ (1 - q / p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by rw [sub_lt_zero]; exact (one_lt_div hp).mpr hpq)
    have h2 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
    have h1' : 0 < 1 - (2 : ℝ) ^ (1 - q / p) := sub_pos.mpr h1
    have h2' : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2
    dsimp [C_row]; positivity
  let M_q : ℝ := C_row * C_x ^ q
  have hMq : 0 < M_q := by dsimp [M_q]; positivity
  have hrow_q : ∀ (n : ℕ) (F : Finset (DyadicRect d)), ∑ R ∈ F, ‖eu (e R) (x n)‖ ^ q ≤ M_q := by
    intro n F
    have h1 := sum_rpow_coord_le_of_dyadicEquiv hp hpq hcu hKu e hu_mult
      (fun F a ↦ (hu_bnd F a).1) (x n) F
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hX.norm_nonneg _) (hx_norm n).2 hq0.le) hCrow.le)
  have hσ_ex : ∀ n : ℕ, ∃ R : DyadicRect d,
      ((3 * M_q * M_b)⁻¹) ^ (1 / (1 - q)) ≤ ‖eu (e R) (x n)‖ ∧
      (3 * M_q * M_a ^ (1 - q))⁻¹ ≤ ‖ex n (u (e R))‖ := fun n ↦ by
    have hsum_R : HasSum (fun R : DyadicRect d ↦ eu (e R) (x n) • u (e R)) (x n) :=
      e.hasSum_iff.mpr (hu_sum (x n))
    have h1 : HasSum (fun R : DyadicRect d ↦ eu (e R) (x n) * ex n (u (e R))) 1 := by
      have hm := hsum_R.map (ex n) (ex n).continuous
      simpa only [Function.comp_def, map_smul, smul_eq_mul, hx_bio n n, ↓reduceIte] using hm
    exact exists_large_pair_of_hasSum_one h1 hq0 hq1 hMq hMa hMb (hrow_q n) (ha_le n) (hb_le n)
  choose σ hσ_a hσ_b using hσ_ex
  let δ_a : ℝ := ((3 * M_q * M_b)⁻¹) ^ (1 / (1 - q))
  let δ_b : ℝ := (3 * M_q * M_a ^ (1 - q))⁻¹
  have hδa : 0 < δ_a := by dsimp [δ_a]; positivity
  have hδb : 0 < δ_b := by dsimp [δ_b]; positivity
  -- Fiber bound on σ from Grothendieck column ℓ^1 bound
  let K_σ : ℕ := Nat.floor (C_G / δ_b) + 1
  have hKσ_pos : 0 < K_σ := Nat.succ_pos _
  let rank : ℕ → ℕ := fun n ↦ ((range n).filter fun m ↦ σ m = σ n).card
  have hrank_lt : ∀ n : ℕ, rank n < K_σ := fun n ↦ by
    let A := insert n ((range n).filter fun m ↦ σ m = σ n)
    have hnot : n ∉ (range n).filter fun m ↦ σ m = σ n := by simp
    have hcard : A.card = rank n + 1 := card_insert_of_notMem hnot
    have hsum_le : (A.card : ℝ) * δ_b ≤ C_G := by
      calc (A.card : ℝ) * δ_b = ∑ _ ∈ A, δ_b := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ A, ‖ex m (u (e (σ n)))‖ := sum_le_sum fun m hm ↦ by
            have hσm : σ m = σ n := by
              rcases mem_insert.mp hm with rfl | hm'
              · rfl
              · exact (mem_filter.mp hm').2
            rw [← hσm]; exact hσ_b m
        _ ≤ C_G := hcol1 (σ n) A
    have hle_div : (rank n + 1 : ℕ) ≤ Nat.floor (C_G / δ_b) := by
      rw [Nat.le_floor_iff (by positivity)]
      rw [hcard] at hsum_le
      rwa [le_div_iff₀ hδb]
    dsimp only [K_σ]; omega
  have hrank_inj : ∀ {m n : ℕ}, rank m = rank n → σ m = σ n → m = n := by
    intro m n hr hσ
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hsub : insert m ((range m).filter fun k ↦ σ k = σ m) ⊆
          (range n).filter fun k ↦ σ k = σ n := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk'
        · exact mem_filter.mpr ⟨mem_range.mpr hlt, hσ⟩
        · rcases mem_filter.mp hk' with ⟨hkm, hσk⟩
          exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hkm).trans hlt), hσk.trans hσ⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp)] at hcard
      change rank m + 1 ≤ rank n at hcard; omega
    · exact heq
    · have hsub : insert n ((range n).filter fun k ↦ σ k = σ n) ⊆
          (range m).filter fun k ↦ σ k = σ m := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk'
        · exact mem_filter.mpr ⟨mem_range.mpr hgt, hσ.symm⟩
        · rcases mem_filter.mp hk' with ⟨hkn, hσk⟩
          exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hkn).trans hgt), hσk.trans hσ.symm⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp)] at hcard
      change rank n + 1 ≤ rank m at hcard; omega
  let ι : ℕ ↪ DyadicRect d :=
    ⟨fun n ↦ offshoot hd (rank n) (σ n), fun m n h ↦ by
      rcases offshoot_injective hd h with ⟨hr, hσ⟩
      exact hrank_inj hr hσ⟩
  -- Equivalence x ~ u ∘ e ∘ ι via the K_σ slices + dyadicSquarePow_biUnion_offshoot
  obtain ⟨C_ux1, hCux1, hdom_ux1⟩ :=
    rademacher_diag_dom_u_by_x hX hp hp2 hu e hcu hCu hu_bnd hx_bas hδa
  obtain ⟨C_xu1, hCxu1, hdom_xu1⟩ :=
    rademacher_diag_dom_x_by_u hX hp hp2 hu e hcu hCu hu_bnd hx_bas hδb
  have hι_eq : ∃ c₂ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c₂ * ‖∑ n ∈ s, a n • u (e (ι n))‖ ≤ ‖∑ n ∈ s, a n • x n‖ ∧
      ‖∑ n ∈ s, a n • x n‖ ≤ C₂ * ‖∑ n ∈ s, a n • u (e (ι n))‖ := by
    let c2p : ℝ := c_u ^ p / (C_u ^ p * (K_σ : ℝ) * (C_ux1 * K_x) ^ p)
    let C2p : ℝ := (KX ^ K_σ * C_xu1 * C_u / c_u) ^ p
    have hc2p : 0 < c2p := by dsimp [c2p]; positivity
    have hC2p : 0 < C2p := by dsimp [C2p]; positivity
    refine ⟨c2p ^ (1 / p), Real.rpow_pos_of_pos hc2p _,
      C2p ^ (1 / p), Real.rpow_pos_of_pos hC2p _, fun s a ↦ ?_⟩
    let sk : ℕ → Finset ℕ := fun k ↦ s.filter fun n ↦ rank n = k
    have hσ_inj_k : ∀ k : ℕ, Set.InjOn σ (sk k) := fun k m hm n hn hσ ↦
      hrank_inj ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm) hσ
    have hs_part : s = (range K_σ).biUnion sk := by
      ext n; simp only [mem_biUnion, mem_range, sk, mem_filter]
      exact ⟨fun hn ↦ ⟨rank n, hrank_lt n, hn, rfl⟩, by rintro ⟨_, _, hn, _⟩; exact hn⟩
    have hsk_disj : ((range K_σ : Finset ℕ) : Set ℕ).PairwiseDisjoint sk := fun k₁ _ k₂ _ hne ↦
      disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    -- Step A: dyadicSquarePow of s.image ι splits EXACTLY across the K_σ offshoot slices
    let wι : DyadicRect d → ℝ := fun Q ↦ ‖a (Function.invFun ι Q)‖
    have hι_img : s.image ι =
        (range K_σ).biUnion fun k ↦ ((sk k).image σ).image (offshoot hd k) := by
      ext Q; simp only [mem_image, mem_biUnion, mem_range, sk, mem_filter]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨rank n, hrank_lt n, σ n, ⟨n, ⟨hn, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨k, _, R, ⟨n, ⟨hn, hrk⟩, rfl⟩, rfl⟩
        exact ⟨n, hn, by subst hrk; rfl⟩
    have hsq_split : dyadicSquarePow p (s.image ι) wι =
        ∑ k ∈ range K_σ, dyadicSquarePow p ((sk k).image σ)
          (fun R ↦ wι (offshoot hd k R)) := by
      rw [hι_img]
      exact dyadicSquarePow_biUnion_offshoot hd hp (range K_σ) (fun k ↦ (sk k).image σ) wι
    -- Step B: On each slice k, relate dyadicSquarePow to ‖∑_{n ∈ sk k} a n • u (e (σ n))‖^p
    -- and to ‖∑_{n ∈ sk k} a n • x n‖^p
    have hslice_u : ∀ k : ℕ,
        c_u ^ p * dyadicSquarePow p ((sk k).image σ) (fun R ↦ wι (offshoot hd k R)) ≤
          ‖∑ n ∈ sk k, a n • u (e (σ n))‖ ^ p ∧
        ‖∑ n ∈ sk k, a n • u (e (σ n))‖ ^ p ≤
          C_u ^ p * dyadicSquarePow p ((sk k).image σ) (fun R ↦ wι (offshoot hd k R)) := by
      intro k
      let bk : DyadicRect d → 𝕜 := fun R ↦ a (Function.invFun ι (offshoot hd k R))
      have hsum_k : ∑ n ∈ sk k, a n • u (e (σ n)) = ∑ R ∈ (sk k).image σ, bk R • u (e R) := by
        rw [sum_image (hσ_inj_k k)]
        refine sum_congr rfl fun n hn ↦ ?_
        have hrk : rank n = k := (mem_filter.mp hn).2
        have hιn : offshoot hd k (σ n) = ι n := by subst hrk; rfl
        dsimp only [bk]; rw [hιn, Function.leftInverse_invFun ι.injective n]
      rcases hu_bnd ((sk k).image σ) bk with ⟨hlo, hhi⟩
      rw [← hsum_k] at hlo hhi
      have hp1' := Real.rpow_le_rpow (mul_nonneg hcu.le (dyadicSquareNorm_nonneg _ _ _)) hlo hp.le
      have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) hhi hp.le
      rw [Real.mul_rpow hcu.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp1'
      rw [Real.mul_rpow hCu.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp2'
      exact ⟨hp1', hp2'⟩
    have hslice_dom : ∀ k : ℕ,
        ‖∑ n ∈ sk k, a n • u (e (σ n))‖ ≤ C_ux1 * ‖∑ n ∈ sk k, a n • x n‖ ∧
        ‖∑ n ∈ sk k, a n • x n‖ ≤ C_xu1 * ‖∑ n ∈ sk k, a n • u (e (σ n))‖ := fun k ↦ by
      let fk : ↥(sk k) → ℕ := Subtype.val
      let gk : ↥(sk k) → DyadicRect d := fun n ↦ σ n.1
      have hfk : Injective fk := Subtype.val_injective
      have hgk : Injective gk := fun a b hab ↦ Subtype.ext (hσ_inj_k k a.2 b.2 hab)
      have h1 := hdom_ux1 fk gk hfk hgk (fun i ↦ hσ_a i.1) (fun i ↦ a i.1)
      have h2 := hdom_xu1 fk gk hfk hgk (fun i ↦ hσ_b i.1) (fun i ↦ a i.1)
      have heq1 : ∑ i : ↥(sk k), a i.1 • u (e (gk i)) = ∑ n ∈ sk k, a n • u (e (σ n)) :=
        Finset.sum_coe_sort (sk k) (fun n ↦ a n • u (e (σ n)))
      have heq2 : ∑ i : ↥(sk k), a i.1 • x (fk i) = ∑ n ∈ sk k, a n • x n :=
        Finset.sum_coe_sort (sk k) (fun n ↦ a n • x n)
      rw [heq1, heq2] at h1 h2
      exact ⟨h1, h2⟩
    -- Step C: Relate ‖∑_{n ∈ s} a n • u (e (ι n))‖^p to dyadicSquarePow p (s.image ι) wι
    have hu_ι_pow :
        c_u ^ p * dyadicSquarePow p (s.image ι) wι ≤ ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p ∧
        ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p ≤ C_u ^ p * dyadicSquarePow p (s.image ι) wι := by
      let bι : DyadicRect d → 𝕜 := fun Q ↦ a (Function.invFun ι Q)
      have hrew : ∑ n ∈ s, a n • u (e (ι n)) = ∑ Q ∈ s.image ι, bι Q • u (e Q) := by
        rw [sum_image (fun _ _ _ _ h ↦ ι.injective h)]
        exact sum_congr rfl fun n _ ↦ by
          dsimp only [bι]; rw [Function.leftInverse_invFun ι.injective n]
      rcases hu_bnd (s.image ι) bι with ⟨hlo, hhi⟩
      rw [← hrew] at hlo hhi
      have hp1' := Real.rpow_le_rpow (mul_nonneg hcu.le (dyadicSquareNorm_nonneg _ _ _)) hlo hp.le
      have hp2' := Real.rpow_le_rpow (hX.norm_nonneg _) hhi hp.le
      rw [Real.mul_rpow hcu.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp1'
      rw [Real.mul_rpow hCu.le (dyadicSquareNorm_nonneg _ _ _), dyadicSquareNorm_rpow hp] at hp2'
      exact ⟨hp1', hp2'⟩
    -- Lower bound: c2p * ‖∑ a n • u (e (ι n))‖^p ≤ ‖∑ a n • x n‖^p
    have hpow_lo : c2p * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p ≤ ‖∑ n ∈ s, a n • x n‖ ^ p := by
      have hproj_k : ∀ k : ℕ, ‖∑ n ∈ sk k, a n • x n‖ ≤ K_x * ‖∑ n ∈ s, a n • x n‖ := fun k ↦ by
        let β : ℕ → 𝕜 := fun n ↦ if n ∈ sk k then 1 else 0
        have hβ : ∀ n ∈ s, ‖β n‖ ≤ 1 := fun n _ ↦ by dsimp [β]; split_ifs <;> simp
        have hsk_sub : sk k ⊆ s := filter_subset (fun n ↦ rank n = k) s
        have hrew : ∑ n ∈ sk k, a n • x n = ∑ n ∈ s, (β n * ex n (∑ m ∈ s, a m • x m)) • x n := by
          rw [← sum_subset hsk_sub]
          · refine sum_congr rfl fun n hn ↦ ?_
            have hns : n ∈ s := hsk_sub hn
            simp only [β, hn, ↓reduceIte, one_mul, hx_bas.eval_sum, hns]
          · intro n _ hnot; simp [β, hnot]
        rw [hrew]; exact hx_mult _ s β hβ
      have hsum_k : ∑ k ∈ range K_σ,
          c_u ^ p * dyadicSquarePow p ((sk k).image σ) (fun R ↦ wι (offshoot hd k R)) ≤
          (K_σ : ℝ) * (C_ux1 * K_x) ^ p * ‖∑ n ∈ s, a n • x n‖ ^ p := by
        calc ∑ k ∈ range K_σ,
              c_u ^ p * dyadicSquarePow p ((sk k).image σ) (fun R ↦ wι (offshoot hd k R))
            ≤ ∑ k ∈ range K_σ, ‖∑ n ∈ sk k, a n • u (e (σ n))‖ ^ p :=
              sum_le_sum fun k _ ↦ (hslice_u k).1
          _ ≤ ∑ k ∈ range K_σ, (C_ux1 * K_x) ^ p * ‖∑ n ∈ s, a n • x n‖ ^ p :=
              sum_le_sum fun k _ ↦ by
                have h1 := ((hslice_dom k).1).trans
                  (mul_le_mul_of_nonneg_left (hproj_k k) hCux1.le)
                rw [← mul_assoc] at h1
                have h2 := Real.rpow_le_rpow (hX.norm_nonneg _) h1 hp.le
                rwa [Real.mul_rpow (by positivity) (hX.norm_nonneg _)] at h2
          _ = (K_σ : ℝ) * (C_ux1 * K_x) ^ p * ‖∑ n ∈ s, a n • x n‖ ^ p := by
              rw [sum_const, card_range, nsmul_eq_mul]; ring
      rw [← mul_sum, ← hsq_split] at hsum_k
      have h1 : c_u ^ p * (C_u ^ p)⁻¹ * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p ≤
          c_u ^ p * dyadicSquarePow p (s.image ι) wι := by
        have hmul := mul_le_mul_of_nonneg_left hu_ι_pow.2
          (by positivity : (0 : ℝ) ≤ c_u ^ p * (C_u ^ p)⁻¹)
        have hrhs : c_u ^ p * (C_u ^ p)⁻¹ * (C_u ^ p * dyadicSquarePow p (s.image ι) wι) =
            c_u ^ p * dyadicSquarePow p (s.image ι) wι := by
          field_simp [(Real.rpow_pos_of_pos hCu p).ne']
        rwa [hrhs] at hmul
      have h2 := h1.trans hsum_k
      have hden_pos : 0 < (K_σ : ℝ) * (C_ux1 * K_x) ^ p := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hden_pos.le)
      have hrhs : ((K_σ : ℝ) * (C_ux1 * K_x) ^ p)⁻¹ *
          ((K_σ : ℝ) * (C_ux1 * K_x) ^ p * ‖∑ n ∈ s, a n • x n‖ ^ p) =
          ‖∑ n ∈ s, a n • x n‖ ^ p := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
      rw [hrhs] at h3
      exact h3.trans_eq' (by
        dsimp only [c2p]; field_simp [(Real.rpow_pos_of_pos hCu p).ne', hden_pos.ne'])
    -- Upper bound: ‖∑ a n • x n‖^p ≤ C2p * ‖∑ a n • u (e (ι n))‖^p
    have hpow_hi : ‖∑ n ∈ s, a n • x n‖ ^ p ≤ C2p * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p := by
      have hsum_x : ∑ n ∈ s, a n • x n = ∑ k ∈ range K_σ, ∑ n ∈ sk k, a n • x n := by
        conv_lhs => rw [hs_part]
        exact sum_biUnion hsk_disj
      have hqtri := norm_sum_range_le_quasi hX (fun k ↦ ∑ n ∈ sk k, a n • x n) K_σ
      rw [← hsum_x] at hqtri
      have hpow_tri := Real.rpow_le_rpow (hX.norm_nonneg _) hqtri hp.le
      rw [Real.mul_rpow (by positivity) (sum_nonneg fun _ _ ↦ hX.norm_nonneg _)] at hpow_tri
      have hsub := rpow_sum_le_sum_rpow_of_nonneg (range K_σ) hp hp1.le
        (f := fun k ↦ ‖∑ n ∈ sk k, a n • x n‖) (fun _ _ ↦ hX.norm_nonneg _)
      have hsum_dom : ∑ k ∈ range K_σ, ‖∑ n ∈ sk k, a n • x n‖ ^ p ≤
          (C_xu1 * C_u) ^ p * dyadicSquarePow p (s.image ι) wι := by
        rw [hsq_split, mul_sum]
        refine sum_le_sum fun k _ ↦ ?_
        have h1 := Real.rpow_le_rpow (hX.norm_nonneg _) (hslice_dom k).2 hp.le
        rw [Real.mul_rpow hCxu1.le (hX.norm_nonneg _)] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (hslice_u k).2 (by positivity))
        rw [← mul_assoc, ← Real.mul_rpow hCxu1.le hCu.le] at h2
        exact h2
      have hcu_inv : dyadicSquarePow p (s.image ι) wι ≤
          (c_u ^ p)⁻¹ * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p := by
        have hmul := mul_le_mul_of_nonneg_left hu_ι_pow.1
          (inv_nonneg.mpr (Real.rpow_pos_of_pos hcu p).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hcu p).ne', one_mul] at hmul
      calc ‖∑ n ∈ s, a n • x n‖ ^ p
          ≤ (KX ^ K_σ) ^ p * ∑ k ∈ range K_σ, ‖∑ n ∈ sk k, a n • x n‖ ^ p :=
            hpow_tri.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ ≤ (KX ^ K_σ) ^ p * ((C_xu1 * C_u) ^ p *
              ((c_u ^ p)⁻¹ * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p)) :=
            mul_le_mul_of_nonneg_left (hsum_dom.trans (mul_le_mul_of_nonneg_left hcu_inv
              (by positivity))) (by positivity)
        _ = C2p * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p := by
            dsimp only [C2p]
            have hmul : (KX ^ K_σ) ^ p * (C_xu1 * C_u) ^ p * (c_u ^ p)⁻¹ =
                (KX ^ K_σ * C_xu1 * C_u / c_u) ^ p := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.inv_rpow hcu.le, ← Real.mul_rpow (by positivity) (by positivity)]
              congr 1; field_simp [hcu.ne']
            calc (KX ^ K_σ) ^ p * ((C_xu1 * C_u) ^ p *
                  ((c_u ^ p)⁻¹ * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p))
                = ((KX ^ K_σ) ^ p * (C_xu1 * C_u) ^ p * (c_u ^ p)⁻¹) *
                    ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p := by ring
              _ = (KX ^ K_σ * C_xu1 * C_u / c_u) ^ p * ‖∑ n ∈ s, a n • u (e (ι n))‖ ^ p := by
                  rw [hmul]
    constructor
    · have hr := Real.rpow_le_rpow
        (mul_nonneg hc2p.le (Real.rpow_nonneg (hX.norm_nonneg _) _)) hpow_lo
        (one_div_pos.mpr hp).le
      rwa [Real.mul_rpow hc2p.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
        ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
    · have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) _) hpow_hi
        (one_div_pos.mpr hp).le
      rwa [Real.mul_rpow hC2p.le (Real.rpow_nonneg (hX.norm_nonneg _) _),
        ← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (hX.norm_nonneg _),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
  -- Step U4b: Bootstrap column ℓ^q bound from x ~ u ∘ e ∘ ι and extract τ : DyadicRect d → ℕ
  obtain ⟨c₂, hc₂, C₂, hC₂, hι_bnd⟩ := hι_eq
  let M_q' : ℝ := ((2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
    ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p)) * (K_x * C_u / (c₂ * c_u)) ^ q
  have hMq' : 0 < M_q' := by
    have h1 : (2 : ℝ) ^ (1 - q / p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by rw [sub_lt_zero]; exact (one_lt_div hp).mpr hpq)
    have h2 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
    have h1' : 0 < 1 - (2 : ℝ) ^ (1 - q / p) := sub_pos.mpr h1
    have h2' : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2
    dsimp [M_q']; positivity
  have hcol_q : ∀ (R : DyadicRect d) (A : Finset ℕ), ∑ n ∈ A, ‖ex n (u (e R))‖ ^ q ≤ M_q' := by
    intro R A
    let wA : DyadicRect d → ℝ := fun Q ↦ ‖ex (Function.invFun ι Q) (u (e R))‖
    have hsum_eq : ∑ n ∈ A, ‖ex n (u (e R))‖ ^ q = ∑ Q ∈ A.image ι, (wA Q) ^ q := by
      rw [sum_image (fun _ _ _ _ h ↦ ι.injective h)]
      exact sum_congr rfl fun n _ ↦ by dsimp [wA]; rw [Function.leftInverse_invFun ι.injective n]
    have hpack := sum_rpow_le_mul_dyadicSquareNorm_rpow hp hpq (A.image ι) (w := wA)
      (fun _ _ ↦ norm_nonneg _)
    let bA : DyadicRect d → 𝕜 := fun Q ↦ ex (Function.invFun ι Q) (u (e R))
    have hbu : ∑ Q ∈ A.image ι, bA Q • u (e Q) = ∑ n ∈ A, ex n (u (e R)) • u (e (ι n)) := by
      rw [sum_image (fun _ _ _ _ h ↦ ι.injective h)]
      exact sum_congr rfl fun n _ ↦ by dsimp [bA]; rw [Function.leftInverse_invFun ι.injective n]
    have hsq_le : dyadicSquareNorm p (A.image ι) wA ≤ K_x * C_u / (c₂ * c_u) := by
      have h1 := (hu_bnd (A.image ι) bA).1
      rw [hbu] at h1
      have h2 := (hι_bnd A (fun n ↦ ex n (u (e R)))).1
      have h3 : ‖∑ n ∈ A, ex n (u (e R)) • x n‖ ≤ K_x * C_u := by
        have hproj := hx_mult (u (e R)) A (fun _ ↦ 1) (fun _ _ ↦ by simp)
        simp only [one_mul] at hproj
        exact hproj.trans (mul_le_mul_of_nonneg_left (hu_norm R).2 hKx.le)
      have h4 := (mul_le_mul_of_nonneg_left h1 hc₂.le).trans (h2.trans h3)
      rw [← mul_assoc] at h4
      rw [le_div_iff₀ (mul_pos hc₂ hcu), mul_comm]; exact h4
    have hpow := Real.rpow_le_rpow (dyadicSquareNorm_nonneg _ _ _) hsq_le hq0.le
    have hCpack_nn : 0 ≤ (2 : ℝ) ^ q * ((1 - (2 : ℝ) ^ (1 - q / p))⁻¹) ^ d *
        ((1 - (2 : ℝ) ^ (-p))⁻¹) ^ (q / p) := by
      have h1 : (2 : ℝ) ^ (1 - q / p) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
          (by rw [sub_lt_zero]; exact (one_lt_div hp).mpr hpq)
      have h2 : (2 : ℝ) ^ (-p) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp)
      have h1' : 0 < 1 - (2 : ℝ) ^ (1 - q / p) := sub_pos.mpr h1
      have h2' : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2
      positivity
    rw [hsum_eq]
    exact hpack.trans (mul_le_mul_of_nonneg_left hpow hCpack_nn)
  have hτ_ex : ∀ R : DyadicRect d, ∃ n : ℕ,
      ((3 * M_q' * M_a)⁻¹) ^ (1 / (1 - q)) ≤ ‖ex n (u (e R))‖ ∧
      (3 * M_q' * M_b ^ (1 - q))⁻¹ ≤ ‖eu (e R) (x n)‖ := fun R ↦ by
    have h1 : HasSum (fun n : ℕ ↦ ex n (u (e R)) * eu (e R) (x n)) 1 := by
      have hm := (hx_sum (u (e R))).map (eu (e R)) (eu (e R)).continuous
      simpa only [Function.comp_def, map_smul, smul_eq_mul, hu_bio (e R) (e R), ↓reduceIte] using hm
    exact exists_large_pair_of_hasSum_one h1 hq0 hq1 hMq' hMb hMa (hcol_q R)
      (fun n ↦ hb_le n R) (fun n ↦ ha_le n R)
  choose τ hτ_b hτ_a using hτ_ex
  let δ_b' : ℝ := ((3 * M_q' * M_a)⁻¹) ^ (1 / (1 - q))
  let δ_a' : ℝ := (3 * M_q' * M_b ^ (1 - q))⁻¹
  have hδb' : 0 < δ_b' := by dsimp [δ_b']; positivity
  have hδa' : 0 < δ_a' := by dsimp [δ_a']; positivity
  -- Fiber bound on τ from row ℓ^q bound
  let K_τ : ℕ := Nat.floor (M_q / δ_a' ^ q) + 1
  have hτ_fiber : ∀ (n : ℕ) (F : Finset (DyadicRect d)), (∀ R ∈ F, τ R = n) → F.card ≤ K_τ := by
    intro n F hF
    have hsum_le : (F.card : ℝ) * δ_a' ^ q ≤ M_q := by
      calc (F.card : ℝ) * δ_a' ^ q = ∑ _ ∈ F, δ_a' ^ q := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ R ∈ F, ‖eu (e R) (x n)‖ ^ q := sum_le_sum fun R hR ↦ by
            rw [← hF R hR]
            exact Real.rpow_le_rpow hδa'.le (hτ_a R) hq0.le
        _ ≤ M_q := hrow_q n F
    have hle : F.card ≤ Nat.floor (M_q / δ_a' ^ q) := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Real.rpow_pos_of_pos hδa' q)]
      exact hsum_le
    dsimp only [K_τ]; omega
  -- Step U5: Hall's marriage theorem on m-step subintervals of coordinate 0
  let i₀ : Fin d := ⟨0, hd⟩
  let m : ℕ := K_τ
  have hKτ_le : K_τ ≤ 2 ^ m := Nat.lt_two_pow_self.le
  let t : DyadicRect d → Finset ℕ := fun R ↦
    ((R i₀).subIntervals m).image fun J ↦ τ (Function.update R i₀ J)
  have hHall : ∀ F : Finset (DyadicRect d), F.card ≤ (F.biUnion t).card := by
    intro F
    let subR : DyadicRect d → Finset (DyadicRect d) := fun R ↦
      ((R i₀).subIntervals m).image fun J ↦ Function.update R i₀ J
    let Q_F : Finset (DyadicRect d) := F.biUnion subR
    have hsubR_disj : (F : Set (DyadicRect d)).PairwiseDisjoint subR := by
      intro R₁ _ R₂ _ hne
      change Disjoint (subR R₁) (subR R₂)
      rw [Finset.disjoint_left]
      intro Q h1 h2
      obtain ⟨J₁, hJ₁, rfl⟩ := mem_image.mp h1
      obtain ⟨J₂, hJ₂, hEq⟩ := mem_image.mp h2
      apply hne; funext i
      by_cases hi : i = i₀
      · subst hi
        have hJ : J₂ = J₁ := by
          have := congrFun hEq i₀; simp only [Function.update_self] at this; exact this
        exact DyadicInterval.eq_of_mem_subIntervals hJ₁ (hJ ▸ hJ₂)
      · have := congrFun hEq i
        simp only [Function.update_of_ne hi] at this; exact this.symm
    have hsubR_card : ∀ R : DyadicRect d, (subR R).card = 2 ^ m := fun R ↦ by
      rw [card_image_of_injective _ (fun J₁ J₂ h ↦ by
        have := congrFun h i₀; simpa only [Function.update_self] using this),
        DyadicInterval.card_subIntervals]
    have hQF_card : Q_F.card = F.card * 2 ^ m := by
      rw [card_biUnion hsubR_disj]
      simp [hsubR_card]
    have himg_sub : Q_F.image τ ⊆ F.biUnion t := by
      intro n hn
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hn
      obtain ⟨R, hR, hQR⟩ := mem_biUnion.mp hQ
      obtain ⟨J, hJ, rfl⟩ := mem_image.mp hQR
      exact mem_biUnion.mpr ⟨R, hR, mem_image_of_mem _ hJ⟩
    have hQF_le : Q_F.card ≤ (Q_F.image τ).card * K_τ := by
      have hpart : Q_F.card = ∑ n ∈ Q_F.image τ, (Q_F.filter fun Q ↦ τ Q = n).card := by
        rw [← card_biUnion]
        · congr 1; ext Q; simp only [mem_biUnion, mem_image, mem_filter]
          exact ⟨fun hQ ↦ ⟨τ Q, ⟨Q, hQ, rfl⟩, hQ, rfl⟩, by rintro ⟨_, _, hQ, _⟩; exact hQ⟩
        · intro n₁ _ n₂ _ hne; exact disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [hpart]
      calc ∑ n ∈ Q_F.image τ, (Q_F.filter fun Q ↦ τ Q = n).card
          ≤ ∑ _ ∈ Q_F.image τ, K_τ :=
            sum_le_sum fun n _ ↦ hτ_fiber n _ (fun Q hQ ↦ (mem_filter.mp hQ).2)
        _ = (Q_F.image τ).card * K_τ := by rw [sum_const, smul_eq_mul]
    have hmul_le : F.card * 2 ^ m ≤ (F.biUnion t).card * 2 ^ m := by
      calc F.card * 2 ^ m = Q_F.card := hQF_card.symm
        _ ≤ (Q_F.image τ).card * K_τ := hQF_le
        _ ≤ (F.biUnion t).card * 2 ^ m :=
            Nat.mul_le_mul (card_le_card himg_sub) hKτ_le
    exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)
  obtain ⟨ηfun, hη_inj, hη_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let η : DyadicRect d ↪ ℕ := ⟨ηfun, hη_inj⟩
  have hΦ_ex : ∀ R : DyadicRect d, ∃ J ∈ (R i₀).subIntervals m, τ (Function.update R i₀ J) = η R :=
    fun R ↦ mem_image.mp (hη_mem R)
  choose Jof hJof_mem hJof_τ using hΦ_ex
  let Φ : DyadicRect d → DyadicRect d := fun R ↦ Function.update R i₀ (Jof R)
  have hΦ0 : ∀ R, Φ R i₀ ∈ (R i₀).subIntervals m := fun R ↦ by
    dsimp [Φ]; rw [Function.update_self]; exact hJof_mem R
  have hΦrest : ∀ R (i : Fin d), i ≠ i₀ → Φ R i = R i := fun R i hi ↦
    Function.update_of_ne hi _ _
  have hΦ_inj : Injective Φ := fun R₁ R₂ heq ↦ by
    funext i
    by_cases hi : i = i₀
    · subst hi; exact DyadicInterval.eq_of_mem_subIntervals (hΦ0 R₁) (heq ▸ hΦ0 R₂)
    · have := congrFun heq i; rw [hΦrest R₁ i hi, hΦrest R₂ i hi] at this; exact this
  -- Compare u ~ u ∘ Φ via dyadicSquarePow_le_of_subIntervals + image_subIntervals_le
  obtain ⟨C_sub, hCsub, hsub_le⟩ := dyadicSquarePow_le_of_subIntervals hd hp hp2 m
  obtain ⟨C_ux2, hCux2, hdom_ux2⟩ :=
    rademacher_diag_dom_u_by_x hX hp hp2 hu e hcu hCu hu_bnd hx_bas hδa'
  obtain ⟨C_xu2, hCxu2, hdom_xu2⟩ :=
    rademacher_diag_dom_x_by_u hX hp hp2 hu e hcu hCu hu_bnd hx_bas hδb'
  have hη_eq : ∃ c₃ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c₃ * ‖∑ R ∈ F, a R • u (e R)‖ ≤ ‖∑ R ∈ F, a R • x (η R)‖ ∧
      ‖∑ R ∈ F, a R • x (η R)‖ ≤ C₃ * ‖∑ R ∈ F, a R • u (e R)‖ := by
    let c3 : ℝ := c_u / (C_ux2 * C_u * C_sub ^ (1 / p))
    let C3 : ℝ := C_xu2 * C_u * ((2 : ℝ) ^ m) ^ (1 / p) / c_u
    refine ⟨c3, by dsimp [c3]; positivity, C3, by dsimp [C3]; positivity, fun F a ↦ ?_⟩
    -- (a) x ∘ η ~ u ∘ e ∘ Φ on F
    have h1 := hdom_ux2 (fun R : ↥F ↦ η R.1) (fun R : ↥F ↦ Φ R.1)
      (hη_inj.comp Subtype.val_injective) (hΦ_inj.comp Subtype.val_injective)
      (fun R ↦ by rw [← hJof_τ R.1]; exact hτ_a (Φ R.1)) (fun R ↦ a R.1)
    have h2 := hdom_xu2 (fun R : ↥F ↦ η R.1) (fun R : ↥F ↦ Φ R.1)
      (hη_inj.comp Subtype.val_injective) (hΦ_inj.comp Subtype.val_injective)
      (fun R ↦ by rw [← hJof_τ R.1]; exact hτ_b (Φ R.1)) (fun R ↦ a R.1)
    have heq1 : ∑ R : ↥F, a R.1 • u (e (Φ R.1)) = ∑ R ∈ F, a R • u (e (Φ R)) :=
      Finset.sum_coe_sort F (fun R ↦ a R • u (e (Φ R)))
    have heq2 : ∑ R : ↥F, a R.1 • x (η R.1) = ∑ R ∈ F, a R • x (η R) :=
      Finset.sum_coe_sort F (fun R ↦ a R • x (η R))
    rw [heq1, heq2] at h1 h2
    -- (b) u ∘ e ∘ Φ ~ u ∘ e on F
    let aΦ : DyadicRect d → 𝕜 := fun Q ↦ a (Function.invFun Φ Q)
    have hsum_Φ : ∑ R ∈ F, a R • u (e (Φ R)) = ∑ Q ∈ F.image Φ, aΦ Q • u (e Q) := by
      rw [sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
      exact sum_congr rfl fun R _ ↦ by dsimp [aΦ]; rw [Function.leftInverse_invFun hΦ_inj R]
    have hw_congr : dyadicSquarePow p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) =
        dyadicSquarePow p (F.image Φ) (fun Q ↦ ∑ R ∈ F.filter (fun R ↦ Φ R = Q), ‖a R‖) := by
      refine dyadicSquarePow_congr p (F.image Φ) fun Q hQ ↦ ?_
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
      dsimp only [aΦ]; rw [Function.leftInverse_invFun hΦ_inj R, sum_eq_single R]
      · intro R' hR' hne; exfalso; exact hne (hΦ_inj (mem_filter.mp hR').2)
      · intro hnot; exfalso; exact hnot (mem_filter.mpr ⟨hR, rfl⟩)
    have hsq_lo : dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤
        C_sub ^ (1 / p) * dyadicSquareNorm p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) := by
      have hs := hsub_le Φ hΦ0 hΦrest F (fun R ↦ ‖a R‖) (fun _ _ ↦ norm_nonneg _)
      rw [← hw_congr] at hs
      have hr := Real.rpow_le_rpow (dyadicSquarePow_nonneg _ _ _) hs (one_div_pos.mpr hp).le
      rw [Real.mul_rpow hCsub.le (dyadicSquarePow_nonneg _ _ _),
        ← dyadicSquareNorm_rpow hp, ← dyadicSquareNorm_rpow hp,
        ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
        ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
      exact hr
    have hsq_hi : dyadicSquareNorm p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) ≤
        ((2 : ℝ) ^ m) ^ (1 / p) * dyadicSquareNorm p F (fun R ↦ ‖a R‖) := by
      have hs := dyadicSquarePow_image_subIntervals_le hd hp m Φ hΦ0 hΦrest F
        (fun R ↦ ‖a R‖) (fun _ _ ↦ norm_nonneg _)
      rw [← hw_congr] at hs
      have hr := Real.rpow_le_rpow (dyadicSquarePow_nonneg _ _ _) hs (one_div_pos.mpr hp).le
      rw [Real.mul_rpow (by positivity) (dyadicSquarePow_nonneg _ _ _),
        ← dyadicSquareNorm_rpow hp, ← dyadicSquareNorm_rpow hp,
        ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
        ← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hr
      exact hr
    have hu_lo : c_u * dyadicSquareNorm p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) ≤
        ‖∑ R ∈ F, a R • u (e (Φ R))‖ := by rw [hsum_Φ]; exact (hu_bnd (F.image Φ) aΦ).1
    have hu_hi : ‖∑ R ∈ F, a R • u (e (Φ R))‖ ≤
        C_u * dyadicSquareNorm p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) := by
      rw [hsum_Φ]; exact (hu_bnd (F.image Φ) aΦ).2
    constructor
    · have hchain : ‖∑ R ∈ F, a R • u (e R)‖ ≤
          (C_u * C_sub ^ (1 / p) * C_ux2 / c_u) * ‖∑ R ∈ F, a R • x (η R)‖ := by
        have ha1 : ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) :=
          (hu_bnd F a).2
        have ha2 : dyadicSquareNorm p (F.image Φ) (fun Q ↦ ‖aΦ Q‖) ≤
            (C_ux2 / c_u) * ‖∑ R ∈ F, a R • x (η R)‖ := by
          have hle := hu_lo.trans h1
          rw [div_mul_eq_mul_div, le_div_iff₀ hcu]; linarith
        calc ‖∑ R ∈ F, a R • u (e R)‖
            ≤ C_u * (C_sub ^ (1 / p) * ((C_ux2 / c_u) * ‖∑ R ∈ F, a R • x (η R)‖)) :=
              ha1.trans (mul_le_mul_of_nonneg_left
                (hsq_lo.trans (mul_le_mul_of_nonneg_left ha2 (by positivity))) hCu.le)
          _ = (C_u * C_sub ^ (1 / p) * C_ux2 / c_u) * ‖∑ R ∈ F, a R • x (η R)‖ := by ring
      have hmul := mul_le_mul_of_nonneg_left hchain (by dsimp [c3]; positivity : 0 ≤ c3)
      have hsimp : c3 * (C_u * C_sub ^ (1 / p) * C_ux2 / c_u) = 1 := by
        dsimp only [c3]
        field_simp [hcu.ne', hCu.ne', hCux2.ne', (Real.rpow_pos_of_pos hCsub _).ne']
      rwa [← mul_assoc, hsimp, one_mul] at hmul
    · have ha1 : dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ c_u⁻¹ * ‖∑ R ∈ F, a R • u (e R)‖ := by
        have hmul := mul_le_mul_of_nonneg_left (hu_bnd F a).1 (inv_nonneg.mpr hcu.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hcu.ne', one_mul] at hmul
      calc ‖∑ R ∈ F, a R • x (η R)‖
          ≤ C_xu2 * (C_u * (((2 : ℝ) ^ m) ^ (1 / p) * (c_u⁻¹ * ‖∑ R ∈ F, a R • u (e R)‖))) :=
            h2.trans (mul_le_mul_of_nonneg_left
              (hu_hi.trans (mul_le_mul_of_nonneg_left
                (hsq_hi.trans (mul_le_mul_of_nonneg_left ha1 (by positivity))) hCu.le)) hCxu2.le)
        _ = C3 * ‖∑ R ∈ F, a R • u (e R)‖ := by dsimp [C3]; field_simp [hcu.ne']
  -- Combine via combinatorial Pełczyński decomposition!
  obtain ⟨π₀, c, hc, C, hC, hπ₀⟩ := pelczynski_equiv_of_embeddings hX hd hp hp2.le hx_bas
    (fun R ↦ u (e R)) ⟨c_u, hcu, C_u, hCu, hu_bnd⟩ ι ⟨c₂, hc₂, C₂, hC₂, hι_bnd⟩ η hη_eq
  let π : ℕ ≃ ℕ := e.symm.trans π₀
  refine ⟨π, NormedSpace.isQuasiEquivalentSeq_iff.mpr
    ⟨NormedSpace.isQuasiDominatedBy_iff.mpr ⟨C, hC, fun s a ↦ ?_⟩,
     NormedSpace.isQuasiDominatedBy_iff.mpr ⟨c⁻¹, inv_pos.mpr hc, fun s a ↦ ?_⟩⟩⟩
  · have hrew_u : ∑ n ∈ s, a n • u n = ∑ R ∈ s.image e.symm, a (e R) • u (e R) := by
      rw [sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact sum_congr rfl fun n _ ↦ by simp
    have hrew_x : ∑ n ∈ s, a n • x (π n) = ∑ R ∈ s.image e.symm, a (e R) • x (π₀ R) := by
      rw [sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact sum_congr rfl fun n _ ↦ by simp [π]
    change ‖∑ n ∈ s, a n • u n‖ ≤ C * ‖∑ n ∈ s, a n • x (π n)‖
    rw [hrew_u, hrew_x]; exact (hπ₀ (s.image e.symm) (fun R ↦ a (e R))).2
  · have hrew_u : ∑ n ∈ s, a n • u n = ∑ R ∈ s.image e.symm, a (e R) • u (e R) := by
      rw [sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact sum_congr rfl fun n _ ↦ by simp
    have hrew_x : ∑ n ∈ s, a n • x (π n) = ∑ R ∈ s.image e.symm, a (e R) • x (π₀ R) := by
      rw [sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact sum_congr rfl fun n _ ↦ by simp [π]
    change ‖∑ n ∈ s, a n • x (π n)‖ ≤ c⁻¹ * ‖∑ n ∈ s, a n • u n‖
    rw [hrew_u, hrew_x]
    have hmul := mul_le_mul_of_nonneg_left (hπ₀ (s.image e.symm) (fun R ↦ a (e R))).1
      (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

/-- **Main Pillar B theorem (UTAP from dyadic square-function basis)**: any quasi-normed space `X`
over `𝕜 ∈ {ℝ, ℂ}` possessing a quasi-unconditional basis `(u, eu)` indexed by `e : DyadicRect d ≃ ℕ`
that is quasi-equivalent to `dyadicSquareNorm p` (`0 < p < 1`, `1 ≤ d`) satisfies
`NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 X`. -/
theorem hasUTAPQuasiUnconditionalBasis_of_dyadicSquareEquiv {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X] {KX : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)} (hu : NormedSpace.IsQuasiUnconditionalBasis u eu)
    (e : DyadicRect d ≃ ℕ)
    (hu_eq : ∃ c_u > (0 : ℝ), ∃ C_u > (0 : ℝ), ∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → 𝕜),
      c_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖) ≤ ‖∑ R ∈ F, a R • u (e R)‖ ∧
      ‖∑ R ∈ F, a R • u (e R)‖ ≤ C_u * dyadicSquareNorm p F (fun R ↦ ‖a R‖)) :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 X := by
  rw [NormedSpace.hasUTAPQuasiUnconditionalBasis_iff_seminormalized hX]
  obtain ⟨c_u, hcu, C_u, hCu, hu_bnd⟩ := hu_eq
  have hu_semi : NormedSpace.IsSeminormalizedQuasiUnconditionalBasis u eu := by
    refine (NormedSpace.isSeminormalizedQuasiUnconditionalBasis_iff u eu).mpr
      ⟨hu, NormedSpace.isQuasiSeminormalizedSeq_iff.mpr ⟨c_u, hcu, C_u, fun n ↦ ?_⟩⟩
    have h1 := hu_bnd {e.symm n} (fun _ ↦ 1)
    have hsq : dyadicSquareNorm p {e.symm n} (fun _ ↦ (1 : ℝ)) = 1 := by
      have hp1' := dyadicSquarePow_singleton hp (e.symm n) (fun _ ↦ (1 : ℝ))
      rw [abs_one, Real.one_rpow, ← dyadicSquareNorm_rpow hp] at hp1'
      have h3 := congrArg (fun t : ℝ ↦ t ^ (1 / p)) hp1'
      rwa [← Real.rpow_mul (dyadicSquareNorm_nonneg _ _ _), mul_one_div_cancel hp.ne',
        Real.rpow_one, Real.one_rpow] at h3
    simpa [hsq] using h1
  refine ⟨⟨u, eu, hu_semi⟩, fun v w ev ew hv hw ↦ ?_⟩
  obtain ⟨πv, hπv⟩ := exists_perm_equiv_of_dyadicSquareEquiv hX hd hp hp1 hu e
    ⟨c_u, hcu, C_u, hCu, hu_bnd⟩ hv
  obtain ⟨πw, hπw⟩ := exists_perm_equiv_of_dyadicSquareEquiv hX hd hp hp1 hu e
    ⟨c_u, hcu, C_u, hCu, hu_bnd⟩ hw
  refine ⟨πv.symm.trans πw, ?_⟩
  have h1 : NormedSpace.IsQuasiEquivalentSeq 𝕜 (u ∘ πv.symm) v := by
    have h := hπv.comp_equiv πv.symm
    have heq : (v ∘ πv) ∘ πv.symm = v := by ext n; simp
    rwa [heq] at h
  have h2 : NormedSpace.IsQuasiEquivalentSeq 𝕜 (u ∘ πv.symm) (w ∘ (πv.symm.trans πw)) :=
    hπw.comp_equiv πv.symm
  exact h1.symm.trans h2

end MainRigidity

end PolydiscHardy

end
