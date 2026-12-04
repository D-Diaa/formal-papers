module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.PolynomialLattice

/-!
# Component-By-Component Construction and Higher-Order QMC Error Bound

This module establishes the exact Walsh-series quadrature error formula for interlaced polynomial
lattice rules on mixed `C^α` functions (`α ≥ 2`) and proves the Component-By-Component (CBC)
existence and higher-order Quasi-Monte Carlo error bound of Dick, Kuo, Le Gia, Nuyens, and Schwab
(2014) in the weighted unanchored Sobolev space `𝒲_{s, α, γ, q, ∞}` simultaneously for every
decay parameter `λ ∈ (1 / α, 1]`.

## Main declarations

- `QMC.interlacedQMC_error_eq_tsum`: exact Walsh-series error formula
  `Q_{b^m, s}(F) - I_s(F) = ∑'_{0 ≠ k} ŵ_k(F)` over dual lattice frequencies (`α ≥ 2`).
- `QMC.cbcRho`: explicit positive constant `ρ_{α, b}(λ)` depending only on `b`, `α`, and `λ`.
- `QMC.exists_interlacedPolyLattice_ho_qmc_error`: existence of an irreducible modulus `P` of
  degree `m` over `ZMod b` and a CBC-constructed generating vector `q ∈ 𝒢_{b, m}^{α s}`
  bounding the quadrature error in the Sobolev space simultaneously for every mixed `C^α`
  function `F`, every integrability exponent `1 ≤ q_int ≤ ∞`, and every `λ ∈ (1 / α, 1]`.
-/

@[expose] public section

open scoped BigOperators ENNReal Polynomial
open MeasureTheory Set Polynomial

namespace QMC

/-! ### Exact Walsh-series error formula -/

/-- Exact Walsh-series error representation for an interlaced polynomial lattice rule on any
mixed `C^α` function `F` (`α ≥ 2`). -/
theorem interlacedQMC_error_eq_tsum {b α m s : ℕ} [hp : Fact b.Prime]
    (hα : 2 ≤ α) {P : (ZMod b)[X]} (hP : P ≠ 0) (hdeg : P.natDegree = m)
    (q : Fin (α * s) → (ZMod b)[X]) {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F)
    [DecidablePred fun k : Fin s → ℕ ↦ inInterlacedDualLattice α m P q k] :
    ((interlacedQMC α m P q F - ∫ x in unitCube s, F x : ℝ) : ℂ) =
      ∑' k : Fin s → ℕ,
        if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0 := by
  classical
  have hb : 1 < b := hp.out.one_lt
  have hα1 : 1 ≤ α := by omega
  have hbC : ((b ^ m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero m hp.out.ne_zero
  have hsum_norm := summable_norm_walshCoeffMulti hb hα hF
  have hsum_pts : ∀ n ∈ Finset.range (b ^ m),
      Summable fun k : Fin s → ℕ ↦
        walshCoeffMulti b k F * walshMulti b k (interlacedPolyLatticePoint α m P q n) :=
    fun n _ ↦ summable_walshCoeffMulti_mul hb hα hF _
  have hQMC_C : (interlacedQMC α m P q F : ℂ) =
      (1 / ((b ^ m : ℕ) : ℂ)) *
        ∑ n ∈ Finset.range (b ^ m),
          ∑' k : Fin s → ℕ,
            walshCoeffMulti b k F * walshMulti b k (interlacedPolyLatticePoint α m P q n) := by
    rw [interlacedQMC_def]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (walshMulti_tsum_eq hb hα hF
      (interlacedPolyLatticePoint_mem_halfOpenUnitCube α m P q n)).symm
  rw [Complex.ofReal_sub, hQMC_C, ← Summable.tsum_finsetSum hsum_pts, ← tsum_mul_left]
  have hterm : ∀ k : Fin s → ℕ,
      (1 / ((b ^ m : ℕ) : ℂ)) *
          (∑ n ∈ Finset.range (b ^ m),
            walshCoeffMulti b k F * walshMulti b k (interlacedPolyLatticePoint α m P q n)) =
        if inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0 := by
    intro k
    rw [← Finset.mul_sum]
    by_cases hdual : inInterlacedDualLattice α m P q k
    · rw [sum_walshMulti_interlacedPolyLatticePoint_of_mem hα1 hP hdeg q k hdual]
      simp only [hdual, ↓reduceIte]
      field_simp
    · rw [sum_walshMulti_interlacedPolyLatticePoint_of_not_mem hα1 hP hdeg q k hdual]
      simp [hdual]
  simp_rw [hterm]
  have hsum_ne0 : Summable fun k : Fin s → ℕ ↦
      if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0 :=
    Summable.of_norm_bounded hsum_norm fun k ↦ by split_ifs <;> simp
  have hsplit : ∀ k : Fin s → ℕ,
      (if inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0) =
        (if k = 0 then walshCoeffMulti b 0 F else 0) +
        (if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [zero_inInterlacedDualLattice]
    · simp [hk0]
  have hsum_zero : Summable fun k : Fin s → ℕ ↦
      if k = 0 then walshCoeffMulti b (0 : Fin s → ℕ) F else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.notMem_singleton.1 hk]
  simp_rw [hsplit]
  rw [hsum_zero.tsum_add hsum_ne0, tsum_ite_eq, walshCoeffMulti_zero, integral_complex_ofReal,
    add_sub_cancel_left]

/-! ### CBC constant `ρ_{α, b}(λ)` and averaging lemmas -/

/-- The positive constant `ρ_{α, b}(λ) = (C_{b, α} (α + 1))^λ * μ_{b, α}(λ)` in the
higher-order QMC CBC error bound, depending only on `b`, `α`, and `λ`. -/
noncomputable def cbcRho (b α : ℕ) (lam : ℝ) : ℝ :=
  (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam * dickWeightSum b α lam

lemma cbcRho_def (b α : ℕ) (lam : ℝ) :
    cbcRho b α lam =
      (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam * dickWeightSum b α lam := rfl

@[simp, grind =]
lemma cbcRho_zero_order (b : ℕ) (lam : ℝ) :
    cbcRho b 0 lam = (dickConst b 0) ^ lam * dickWeightSum b 0 lam := by
  simp [cbcRho]

lemma cbcRho_pos {b α : ℕ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) :
    0 < cbcRho b α lam := by
  have hd := dickWeightSum_pos hb hα hlam
  have hc : 0 < dickConst b α * ((α + 1 : ℕ) : ℝ) :=
    mul_pos (dickConst_pos hb α) (by positivity)
  rw [cbcRho_def]
  exact mul_pos (Real.rpow_pos_of_pos hc _) hd

/-- 1D Dick-weight sum over positive multiples of `b ^ (α * m)`:
`∑' k : ℕ, (if k ≠ 0 ∧ b ^ (α * m) ∣ k then b ^ (-lam * dickWeight b α k) else 0) ≤
  b ^ (-m) * dickWeightSum b α lam` for `lam > 1 / α`. -/
private lemma tsum_dickWeight_dvd_pow_le {b α m : ℕ} {lam : ℝ} (hb : 1 < b) (hα : 1 ≤ α)
    (hlam : 1 / (α : ℝ) < lam) :
    ∑' k : ℕ, (if k ≠ 0 ∧ b ^ (α * m) ∣ k
      then (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) else 0) ≤
      (b : ℝ) ^ (-(m : ℝ)) * dickWeightSum b α lam := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hαlam : 1 < lam * (α : ℝ) := by rwa [div_lt_iff₀ hαpos] at hlam
  have h1d_raw := summable_dickWeight_rpow hb hα hlam
  have h1d : Summable fun ℓ : ℕ ↦
      if ℓ = 0 then (0 : ℝ) else (b : ℝ) ^ (-lam * (dickWeight b α ℓ : ℝ)) := by
    refine h1d_raw.congr fun ℓ ↦ ?_
    split_ifs with h0
    · rfl
    · rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf
  have htsum_1d : ∑' ℓ : ℕ,
      (if ℓ = 0 then (0 : ℝ) else (b : ℝ) ^ (-lam * (dickWeight b α ℓ : ℝ))) ≤
      dickWeightSum b α lam := by
    have h := tsum_dickWeight_rpow_le hb hα hlam
    refine le_trans (le_of_eq (tsum_congr fun ℓ ↦ ?_)) h
    split_ifs with h0
    · rfl
    · rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf
  have hbound_fin : ∀ s : Finset ℕ,
      ∑ k ∈ s, (if k ≠ 0 ∧ b ^ (α * m) ∣ k
        then (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) else 0) ≤
      (b : ℝ) ^ (-(m : ℝ)) * dickWeightSum b α lam := by
    intro s
    let s' := s.filter fun k ↦ k ≠ 0 ∧ b ^ (α * m) ∣ k
    have heq_s : ∑ k ∈ s, (if k ≠ 0 ∧ b ^ (α * m) ∣ k
          then (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) else 0) =
        ∑ k ∈ s', (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) := by
      rw [← Finset.sum_filter]
    rw [heq_s]
    have hinj : Set.InjOn (fun k ↦ k / b ^ (α * m)) s' := by
      intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨_, q₁, rfl⟩ := (Finset.mem_filter.1 hk₁).2
      obtain ⟨_, q₂, rfl⟩ := (Finset.mem_filter.1 hk₂).2
      dsimp at heq
      rw [Nat.mul_div_cancel_left _ (by positivity),
        Nat.mul_div_cancel_left _ (by positivity)] at heq
      rw [heq]
    have hle_img : ∑ k ∈ s', (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) ≤
        ∑ ℓ ∈ s'.image (fun k ↦ k / b ^ (α * m)),
          (b : ℝ) ^ (-(m : ℝ)) *
            (if ℓ = 0 then (0 : ℝ) else (b : ℝ) ^ (-lam * (dickWeight b α ℓ : ℝ))) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk0, q, rfl⟩ := (Finset.mem_filter.1 hk).2
      have hq0 : q ≠ 0 := fun h ↦ hk0 (by simp [h])
      rw [Nat.mul_div_cancel_left _ (by positivity)]
      simp only [hq0, ↓reduceIte]
      rw [← Real.rpow_add hbpos]
      refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
      have hdw : dickWeight b α q + α * m ≤ dickWeight b α (b ^ (α * m) * q) := by
        have h1 := dickWeight_mul_pow_ge hb (M := α * m) hα hq0
        rwa [mul_comm q] at h1
      have hdwR : (dickWeight b α q : ℝ) + (α : ℝ) * (m : ℝ) ≤
          (dickWeight b α (b ^ (α * m) * q) : ℝ) := by exact_mod_cast hdw
      have hm_le : (m : ℝ) ≤ lam * ((α : ℝ) * (m : ℝ)) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      nlinarith
    calc ∑ k ∈ s', (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ))
        ≤ ∑ ℓ ∈ s'.image (fun k ↦ k / b ^ (α * m)),
            (b : ℝ) ^ (-(m : ℝ)) *
              (if ℓ = 0 then (0 : ℝ)
               else (b : ℝ) ^ (-lam * (dickWeight b α ℓ : ℝ))) := hle_img
      _ = (b : ℝ) ^ (-(m : ℝ)) *
            ∑ ℓ ∈ s'.image (fun k ↦ k / b ^ (α * m)),
              (if ℓ = 0 then (0 : ℝ)
               else (b : ℝ) ^ (-lam * (dickWeight b α ℓ : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ (b : ℝ) ^ (-(m : ℝ)) * dickWeightSum b α lam := by
          gcongr
          exact (h1d.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans htsum_1d
  have hsum_dvd : Summable fun k : ℕ ↦
      if k ≠ 0 ∧ b ^ (α * m) ∣ k
      then (b : ℝ) ^ (-lam * (dickWeight b α k : ℝ)) else 0 :=
    summable_of_sum_le (fun k ↦ by split_ifs <;> positivity) hbound_fin
  exact hsum_dvd.tsum_le_of_sum_le hbound_fin

/-- Average congruence hit count over a block `q_blk ∈ (polyLatticeGenSet b m) ^ α`:
for irreducible `P` of degree `m ≥ 1`, any polynomial `R`, and any `α`-tuple of polynomials `c`
with `deg(c_r) < m` not all zero, at most `(b ^ m - 1) ^ (α - 1)` choices of
`q_blk ∈ 𝒢_{b, m}^α` satisfy `P ∣ R + ∑_{r : Fin α} c_r * q_blk_r`. -/
private lemma card_filter_dvd_block_le {b α m : ℕ} [hp : Fact b.Prime]
    (hm : 1 ≤ m) {P : (ZMod b)[X]} (hirr : Irreducible P) (hdeg : P.natDegree = m)
    (R : (ZMod b)[X]) (c : Fin α → (ZMod b)[X]) (hc_deg : ∀ r, (c r).natDegree < m)
    (hc_nz : ∃ r₀ : Fin α, c r₀ ≠ 0)
    [DecidablePred fun q_blk : Fin α → (ZMod b)[X] ↦ P ∣ R + ∑ r : Fin α, c r * q_blk r] :
    ((Fintype.piFinset fun _ : Fin α ↦ polyLatticeGenSet b m).filter
      fun q_blk : Fin α → (ZMod b)[X] ↦ P ∣ R + ∑ r : Fin α, c r * q_blk r).card ≤
      (b ^ m - 1) ^ (α - 1) := by
  classical
  have : NeZero b := ⟨hp.out.ne_zero⟩
  rcases hc_nz with ⟨r₀, hr₀⟩
  have hnot_dvd : ¬ (P ∣ c r₀) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hr₀
    have := hc_deg r₀
    omega
  have hcop : IsCoprime P (c r₀) := hirr.coprime_iff_not_dvd.2 hnot_dvd
  let Rest := {r : Fin α // r ≠ r₀}
  let G_rest : Finset (Rest → (ZMod b)[X]) :=
    Fintype.piFinset fun _ : Rest ↦ polyLatticeGenSet b m
  let proj : (Fin α → (ZMod b)[X]) → (Rest → (ZMod b)[X]) := fun q_blk r ↦ q_blk r.1
  let S_hit := (Fintype.piFinset fun _ : Fin α ↦ polyLatticeGenSet b m).filter
    fun q_blk : Fin α → (ZMod b)[X] ↦ P ∣ R + ∑ r : Fin α, c r * q_blk r
  have hmaps : ∀ q_blk ∈ S_hit, proj q_blk ∈ G_rest := by
    intro q_blk hq
    rw [Fintype.mem_piFinset]
    intro r
    exact (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hq).1) r.1
  have hinj : Set.InjOn proj ↑S_hit := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    funext r
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      have hsame : ∑ u ∈ Finset.univ.erase r, c u * q₁ u =
          ∑ u ∈ Finset.univ.erase r, c u * q₂ u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ r := (Finset.mem_erase.1 hu).1
        have hproj := congrFun heq ⟨u, hne⟩
        dsimp [proj] at hproj
        rw [hproj]
      have hdvd_diff : P ∣ c r * (q₁ r - q₂ r) := by
        have hsum1 : ∑ u : Fin α, c u * q₁ u =
            c r * q₁ r + ∑ u ∈ Finset.univ.erase r, c u * q₁ u :=
          (Finset.add_sum_erase Finset.univ (fun u ↦ c u * q₁ u) (Finset.mem_univ r)).symm
        have hsum2 : ∑ u : Fin α, c u * q₂ u =
            c r * q₂ r + ∑ u ∈ Finset.univ.erase r, c u * q₂ u :=
          (Finset.add_sum_erase Finset.univ (fun u ↦ c u * q₂ u) (Finset.mem_univ r)).symm
        have hsub_dvd := dvd_sub hq₁.2 hq₂.2
        have halg : (R + ∑ u : Fin α, c u * q₁ u) - (R + ∑ u : Fin α, c u * q₂ u) =
            c r * (q₁ r - q₂ r) := by
          rw [hsum1, hsum2, hsame]; ring
        rwa [halg] at hsub_dvd
      have hdvd_q : P ∣ q₁ r - q₂ r := hcop.dvd_of_dvd_mul_left hdvd_diff
      by_contra hneq
      have hsub_ne : q₁ r - q₂ r ≠ 0 := sub_ne_zero.2 hneq
      have hdeg1 := (mem_polyLatticeGenSet hm |>.1 ((Fintype.mem_piFinset.1 hq₁.1) r)).2
      have hdeg2 := (mem_polyLatticeGenSet hm |>.1 ((Fintype.mem_piFinset.1 hq₂.1) r)).2
      have hdeg_sub : (q₁ r - q₂ r).natDegree < m :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg1 hdeg2)
      have hdeg_ge := Polynomial.natDegree_le_of_dvd hdvd_q hsub_ne
      omega
    · exact congrFun heq ⟨r, hrr₀⟩
  calc S_hit.card
      ≤ G_rest.card := Finset.card_le_card_of_injOn proj hmaps hinj
    _ = (b ^ m - 1) ^ (α - 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, card_polyLatticeGenSet]
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-! ### CBC inductive construction and simultaneous `∀ λ ∈ (1 / α, 1]` error bound -/

/-- Prepend an `α`-block `q_blk : Fin α → (ZMod b)[X]` in front of an `α * d`-vector
`q_tail : Fin (α * d) → (ZMod b)[X]` to form an `α * (d + 1)`-vector. -/
private def consBlock {α d : ℕ} {R : Type*} (q_blk : Fin α → R) (q_tail : Fin (α * d) → R)
    (idx : Fin (α * (d + 1))) : R :=
  if h : idx.1 < α then
    q_blk ⟨idx.1, h⟩
  else
    q_tail ⟨idx.1 - α, by
      have hmul : α * (d + 1) = α * d + α := by ring
      omega⟩

private lemma consBlock_head {α d : ℕ} {R : Type*} (q_blk : Fin α → R)
    (q_tail : Fin (α * d) → R) (r : Fin α) :
    consBlock q_blk q_tail ⟨r.1, by nlinarith [r.2]⟩ = q_blk r := by
  simp [consBlock, r.2]

private lemma consBlock_tail {α d : ℕ} {R : Type*} (q_blk : Fin α → R)
    (q_tail : Fin (α * d) → R) (idx : Fin (α * d)) :
    consBlock q_blk q_tail ⟨α + idx.1, by
      have hmul : α * (d + 1) = α + α * d := by ring
      omega⟩ = q_tail idx := by
  have hnot : ¬ (α + idx.1 < α) := by omega
  simp [consBlock, hnot]

/-- Decompose the dual-lattice polynomial sum of `consBlock q_blk q_tail` on `Fin.cons k0 k_tail`
as the `0`-th coordinate block plus the tail sum. -/
private lemma sum_deinterlaceMulti_consBlock {b α m d : ℕ} [Fact b.Prime] (hα : 1 ≤ α)
    (q_blk : Fin α → (ZMod b)[X]) (q_tail : Fin (α * d) → (ZMod b)[X])
    (k0 : ℕ) (k_tail : Fin d → ℕ) :
    (∑ idx : Fin (α * (d + 1)),
        natToPoly b m (deinterlaceMulti b α (Fin.cons k0 k_tail) idx) *
          consBlock q_blk q_tail idx) =
      (∑ idx : Fin (α * d),
        natToPoly b m (deinterlaceMulti b α k_tail idx) * q_tail idx) +
      (∑ r : Fin α, natToPoly b m (deinterlaceNat b α k0 r) * q_blk r) := by
  have hα0 : 0 < α := by omega
  have hmul_eq : α * (d + 1) = α + α * d := by ring
  let e : Fin α ⊕ Fin (α * d) ≃ Fin (α * (d + 1)) :=
    { toFun := Sum.elim (fun r ↦ ⟨r.1, by nlinarith [r.2]⟩)
        (fun idx ↦ ⟨α + idx.1, by have := idx.2; omega⟩)
      invFun := fun idx ↦
        if h : idx.1 < α then Sum.inl ⟨idx.1, h⟩
        else Sum.inr ⟨idx.1 - α, by have := idx.2; omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl r => simp [r.2]
        | inr idx =>
          have hnot : ¬ (α + idx.1 < α) := by omega
          simp [hnot]
      right_inv := fun idx ↦ by
        by_cases h : idx.1 < α
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    change natToPoly b m (deinterlaceMulti b α (Fin.cons k0 k_tail)
        ⟨α + idx.1, by have := idx.2; omega⟩) *
        consBlock q_blk q_tail ⟨α + idx.1, by have := idx.2; omega⟩ =
      natToPoly b m (deinterlaceMulti b α k_tail idx) * q_tail idx
    rw [consBlock_tail]
    congr 2
    rw [deinterlaceMulti_def, deinterlaceMulti_def]
    simp only [hα0, ↓reduceDIte]
    have hdiv : (α + idx.1) / α = idx.1 / α + 1 := by
      rw [Nat.add_div_left _ hα0, add_comm]
    have hmod : (α + idx.1) % α = idx.1 % α := Nat.add_mod_left α idx.1
    have hmul_comm : (d + 1) * α = α + α * d := by ring
    have hfin_k : (⟨(α + idx.1) / α,
        (Nat.div_lt_iff_lt_mul hα0).2 (by have := idx.2; omega)⟩ : Fin (d + 1)) =
        Fin.succ ⟨idx.1 / α, (Nat.div_lt_iff_lt_mul hα0).2 (by linarith [idx.2])⟩ := by
      ext; exact hdiv
    have hfin_r : (⟨(α + idx.1) % α, Nat.mod_lt _ hα0⟩ : Fin α) =
        ⟨idx.1 % α, Nat.mod_lt idx.1 hα0⟩ := by
      ext; exact hmod
    rw [hfin_k, Fin.cons_succ, hfin_r]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    change natToPoly b m (deinterlaceMulti b α (Fin.cons k0 k_tail)
        ⟨r.1, by nlinarith [r.2]⟩) * consBlock q_blk q_tail ⟨r.1, by nlinarith [r.2]⟩ =
      natToPoly b m (deinterlaceNat b α k0 r) * q_blk r
    rw [consBlock_head]
    congr 2
    have hblk := deinterlaceMulti_block (b := b) (α := α) (s := d + 1) hα
      (Fin.cons k0 k_tail) 0 r
    simpa using hblk

/-- Multivariate Walsh weight `W(k)` appearing in the `L^1` Walsh-series error bound:
`W(k) = (dickConst b α * (α + 1)) ^ |supp k| * γ(supp k) * b ^ (-dickWeightMulti b α k)`. -/
private noncomputable def cbcTerm {s : ℕ} (b α : ℕ) (γ : Finset (Fin s) → ℝ)
    (k : Fin s → ℕ) : ℝ :=
  (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ (freqSupport k).card *
    γ (freqSupport k) * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ))

private lemma cbcTerm_nonneg {s b α : ℕ} {γ : Finset (Fin s) → ℝ} (hb : 1 < b)
    (hγ : ∀ u, 0 ≤ γ u) (k : Fin s → ℕ) : 0 ≤ cbcTerm b α γ k := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  unfold cbcTerm
  exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (dickConst_pos hb α).le (by positivity)) _)
    (hγ _)) (zpow_nonneg hbpos.le _)

private lemma cbcTerm_rpow {s b α : ℕ} {γ : Finset (Fin s) → ℝ} (hb : 1 < b)
    (hγ : ∀ u, 0 ≤ γ u) (k : Fin s → ℕ) (lam : ℝ) :
    (cbcTerm b α γ k) ^ lam =
      ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ (freqSupport k).card *
        (γ (freqSupport k)) ^ lam * (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hcpos : 0 ≤ dickConst b α * ((α + 1 : ℕ) : ℝ) :=
    mul_nonneg (dickConst_pos hb α).le (by positivity)
  unfold cbcTerm
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hcpos _) (hγ _)) (zpow_nonneg hbpos.le _),
    Real.mul_rpow (pow_nonneg hcpos _) (hγ _), ← Real.rpow_natCast_mul hcpos,
    mul_comm ((freqSupport k).card : ℝ) lam, Real.rpow_mul hcpos, Real.rpow_natCast,
    ← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]
  congr 2; push_cast; ring

private lemma summable_cbcTerm_rpow {s b α : ℕ} {γ : Finset (Fin s) → ℝ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) (hγ : ∀ u, 0 ≤ γ u) :
    Summable fun k : Fin s → ℕ ↦ (cbcTerm b α γ k) ^ lam := by
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hcpos : 0 < dickConst b α * ((α + 1 : ℕ) : ℝ) :=
    mul_pos (dickConst_pos hb α) (by positivity)
  let M : ℝ := (Finset.univ : Finset (Finset (Fin s))).sup' Finset.univ_nonempty
    fun u ↦ ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ u.card * (γ u) ^ lam
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _)
    (fun k ↦ ?_) ((summable_dickWeightMulti_rpow hb hα hlam s).mul_left M)
  rw [cbcTerm_rpow hb hγ k lam]
  have hle : ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ (freqSupport k).card *
      (γ (freqSupport k)) ^ lam ≤ M :=
    Finset.le_sup' (f := fun u : Finset (Fin s) ↦
      ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ u.card * (γ u) ^ lam) (Finset.mem_univ _)
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Subadditivity of `x ↦ x ^ λ` (`0 < λ ≤ 1`) for an arbitrary nonnegative summable `tsum`:
`(∑' a, f a) ^ λ ≤ ∑' a, (f a) ^ λ` whenever `Summable (fun a ↦ (f a) ^ λ)`. -/
private lemma rpow_tsum_le_tsum_rpow {ι : Type*} {f : ι → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hsum : Summable f) (hsum_rpow : Summable fun i ↦ (f i) ^ lam) :
    (∑' i, f i) ^ lam ≤ ∑' i, (f i) ^ lam := by
  have hlim1 : Filter.Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, f i) ^ lam)
      Filter.atTop (nhds ((∑' i, f i) ^ lam)) :=
    ((Real.continuous_rpow_const h0.le).tendsto _).comp hsum.hasSum
  have hlim2 : Filter.Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (f i) ^ lam)
      Filter.atTop (nhds (∑' i, (f i) ^ lam)) :=
    hsum_rpow.hasSum
  exact le_of_tendsto_of_tendsto hlim1 hlim2
    (Filter.Eventually.of_forall fun s ↦ rpow_sum_le_sum_rpow s (fun i _ ↦ hf i) h0 h1)

/-- Full sum of `(cbcTerm b α γ k) ^ lam` over all `k : Fin s → ℕ` with fixed support
`u : Finset (Fin s)` is bounded by `(γ u) ^ lam * (cbcRho b α lam) ^ u.card`. -/
private lemma tsum_cbcTerm_rpow_of_support_le
    {s b α : ℕ} {γ : Finset (Fin s) → ℝ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) (hγ : ∀ u, 0 ≤ γ u)
    (u : Finset (Fin s)) :
    (∑' k : Fin s → ℕ, if freqSupport k = u then (cbcTerm b α γ k) ^ lam else 0) ≤
      (γ u) ^ lam * (cbcRho b α lam) ^ u.card := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have h1d_raw := summable_dickWeight_rpow hb hα hlam
  have h1d : Summable fun m : ℕ ↦
      if m = 0 then (0 : ℝ) else (b : ℝ) ^ (-lam * (dickWeight b α m : ℝ)) := by
    refine h1d_raw.congr fun m ↦ ?_
    split_ifs with h0
    · rfl
    · rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf
  have htsum_1d : ∑' m : ℕ,
      (if m = 0 then (0 : ℝ) else (b : ℝ) ^ (-lam * (dickWeight b α m : ℝ))) ≤
      dickWeightSum b α lam := by
    have h := tsum_dickWeight_rpow_le hb hα hlam
    refine le_trans (le_of_eq (tsum_congr fun m ↦ ?_)) h
    split_ifs with h0
    · rfl
    · rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf
  have hsum_dw : Summable fun k : Fin s → ℕ ↦
      if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
      (summable_dickWeightMulti_rpow hb hα hlam s)
  have hrew : (fun k : Fin s → ℕ ↦
        if freqSupport k = u then (cbcTerm b α γ k) ^ lam else 0) =
      fun k ↦ (((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ u.card * (γ u) ^ lam) *
        (if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0) := by
    ext k
    split_ifs with hku
    · rw [cbcTerm_rpow hb hγ k lam, hku]
    · simp
  rw [hrew, tsum_mul_left]
  have hprod_le : (∑' k : Fin s → ℕ,
        if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0) ≤
      (dickWeightSum b α lam) ^ u.card := by
    let g : Fin s → ℕ → ℝ := fun j m ↦
      if j ∈ u then (if m = 0 then 0 else (b : ℝ) ^ (-lam * (dickWeight b α m : ℝ)))
      else (if m = 0 then 1 else 0)
    have hterm_prod : ∀ k : Fin s → ℕ,
        (if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0) =
          ∏ j : Fin s, g j (k j) := by
      intro k
      by_cases hku : freqSupport k = u
      · rw [ite_eq_left_iff.2 fun hn ↦ absurd hku hn]
        have hprod_eq : ∏ j : Fin s, g j (k j) =
            ∏ j : Fin s, (b : ℝ) ^ (-lam * (dickWeight b α (k j) : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [g]
          by_cases hju : j ∈ u
          · have hkj : k j ≠ 0 := by
              rw [← hku, mem_freqSupport] at hju; exact hju
            simp [hju, hkj]
          · have hkj : k j = 0 := by
              rw [← hku, mem_freqSupport] at hju; push Not at hju; exact hju
            simp [hju, hkj]
        rw [hprod_eq, ← Real.rpow_sum_of_pos hbpos]
        congr 1
        rw [dickWeightMulti_def]
        push_cast
        rw [Finset.mul_sum]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hku]
        symm
        have hex : ∃ j : Fin s, (j ∈ freqSupport k) ≠ (j ∈ u) := by
          by_contra hall
          push Not at hall
          apply hku
          ext j
          exact eq_iff_iff.1 (hall j)
        rcases hex with ⟨j, hj⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        dsimp only [g]
        by_cases hju : j ∈ u
        · have hkj : k j = 0 := by
            by_contra hne
            have h1 : j ∈ freqSupport k := mem_freqSupport.2 hne
            exact hj (by simp [h1, hju])
          simp [hju, hkj]
        · have hkj : k j ≠ 0 := by
            intro h0
            have h1 : j ∉ freqSupport k := by rw [mem_freqSupport]; exact not_not.2 h0
            exact hj (by simp [h1, hju])
          simp [hju, hkj]
    have hg_nonneg : ∀ j m, 0 ≤ g j m := fun j m ↦ by
      dsimp only [g]; split_ifs <;> positivity
    have hbound_fin : ∀ F : Finset (Fin s → ℕ),
        ∑ k ∈ F,
          (if freqSupport k = u
           then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0) ≤
          (dickWeightSum b α lam) ^ u.card := by
      intro F
      let M := F.sup fun k ↦ Finset.univ.sup fun j : Fin s ↦ k j + 1
      have hsub : F ⊆ Fintype.piFinset fun _ : Fin s ↦ Finset.range M := by
        intro k hk
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        have hle : k j + 1 ≤ M :=
          le_trans (Finset.le_sup (f := fun j : Fin s ↦ k j + 1) (Finset.mem_univ j))
            (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun j : Fin s ↦ k j + 1) hk)
        omega
      calc ∑ k ∈ F,
              (if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0)
          = ∑ k ∈ F, ∏ j : Fin s, g j (k j) := Finset.sum_congr rfl fun k _ ↦ hterm_prod k
        _ ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range M),
              ∏ j : Fin s, g j (k j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              Finset.prod_nonneg fun j _ ↦ hg_nonneg j (k j)
        _ = ∏ j : Fin s, ∑ m ∈ Finset.range M, g j m :=
            Finset.sum_prod_piFinset (Finset.range M) g
        _ ≤ ∏ j : Fin s, (if j ∈ u then dickWeightSum b α lam else 1) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hg_nonneg j m)
              fun j _ ↦ ?_
            dsimp only [g]
            by_cases hju : j ∈ u
            · simp only [hju, ↓reduceIte]
              exact (h1d.sum_le_tsum _ fun m _ ↦ by split_ifs <;> positivity).trans htsum_1d
            · simp only [hju, ↓reduceIte]
              by_cases hM0 : 0 < M
              · rw [Finset.sum_ite_eq' (Finset.range M) 0 (fun _ ↦ (1 : ℝ)),
                  ite_eq_left_iff.2 fun hn ↦ absurd (Finset.mem_range.2 hM0) hn]
              · simp [Nat.eq_zero_of_not_pos hM0]
        _ = (dickWeightSum b α lam) ^ u.card := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1
            have hfilt : (Finset.univ : Finset (Fin s)).filter (· ∈ u) = u := by
              ext j; simp
            rw [hfilt]
    exact hsum_dw.tsum_le_of_sum_le hbound_fin
  calc (((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ u.card * (γ u) ^ lam) *
          (∑' k : Fin s → ℕ,
            if freqSupport k = u then (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) else 0)
      ≤ (((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam) ^ u.card * (γ u) ^ lam) *
          (dickWeightSum b α lam) ^ u.card := by
        gcongr
        exact mul_nonneg (pow_nonneg (Real.rpow_nonneg (mul_nonneg (dickConst_pos hb α).le
          (by positivity)) _) _) (Real.rpow_nonneg (hγ u) _)
    _ = (γ u) ^ lam * (cbcRho b α lam) ^ u.card := by
        rw [cbcRho_def, mul_pow]; ring

/-- Full sum of `(cbcTerm b α γ k) ^ lam` over all `k : Fin (d + 1) → ℕ` with `k 0 ≠ 0` and
`b ^ (α * m) ∣ k 0` is bounded by `b ^ (-m)` times the shifted subset-weight sum. -/
private lemma tsum_cbcTerm_rpow_head_dvd_le
    {d b α m : ℕ} {γ : Finset (Fin (d + 1)) → ℝ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) (hγ : ∀ u, 0 ≤ γ u) :
    (∑' k : Fin (d + 1) → ℕ,
      if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0) ≤
      (b : ℝ) ^ (-(m : ℝ)) *
        ∑ u' : Finset (Fin d),
          (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hcpos : 0 ≤ dickConst b α * ((α + 1 : ℕ) : ℝ) :=
    mul_nonneg (dickConst_pos hb α).le (by positivity)
  let γ' : Finset (Fin d) → ℝ := fun u' ↦ γ (insert 0 (u'.map (Fin.succEmb d)))
  have hγ' : ∀ u', 0 ≤ γ' u' := fun u' ↦ hγ _
  let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
    { toFun := fun k ↦ (k 0, Fin.tail k)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun k ↦ Fin.cons_self_tail k
      right_inv := fun p ↦ by ext <;> simp }
  have hcons_supp : ∀ (k0 : ℕ) (kt : Fin d → ℕ), k0 ≠ 0 →
      freqSupport (Fin.cons k0 kt) = insert 0 ((freqSupport kt).map (Fin.succEmb d)) := by
    intro k0 kt hk0
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [mem_freqSupport, hk0]
    · simp [mem_freqSupport]
  have hcons_card : ∀ (k0 : ℕ) (kt : Fin d → ℕ), k0 ≠ 0 →
      (freqSupport (Fin.cons k0 kt)).card = (freqSupport kt).card + 1 := by
    intro k0 kt hk0
    rw [hcons_supp k0 kt hk0, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hfactor : ∀ (k0 : ℕ) (kt : Fin d → ℕ),
      (if k0 ≠ 0 ∧ b ^ (α * m) ∣ k0 then (cbcTerm b α γ (Fin.cons k0 kt)) ^ lam else 0) =
        ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
          (if k0 ≠ 0 ∧ b ^ (α * m) ∣ k0
           then (b : ℝ) ^ (-lam * (dickWeight b α k0 : ℝ)) else 0)) *
          (cbcTerm b α γ' kt) ^ lam := by
    intro k0 kt
    by_cases h : k0 ≠ 0 ∧ b ^ (α * m) ∣ k0
    · rw [ite_eq_left_iff.2 fun hn ↦ absurd h hn, ite_eq_left_iff.2 fun hn ↦ absurd h hn]
      rw [cbcTerm_rpow hb hγ _ lam, cbcTerm_rpow hb hγ' kt lam,
        hcons_card k0 kt h.1, hcons_supp k0 kt h.1, pow_succ, dickWeightMulti_cons]
      have hpow_add :
          (b : ℝ) ^ (-lam * ((dickWeight b α k0 + dickWeightMulti b α kt : ℕ) : ℝ)) =
          (b : ℝ) ^ (-lam * (dickWeight b α k0 : ℝ)) *
            (b : ℝ) ^ (-lam * (dickWeightMulti b α kt : ℝ)) := by
        rw [← Real.rpow_add hbpos]; congr 1; push_cast; ring
      rw [hpow_add]; dsimp only [γ']; ring
    · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp h, ite_eq_right_iff.2 fun hp ↦ absurd hp h]
      ring
  have hsum_k0 : Summable fun k0 : ℕ ↦
      (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
        (if k0 ≠ 0 ∧ b ^ (α * m) ∣ k0
         then (b : ℝ) ^ (-lam * (dickWeight b α k0 : ℝ)) else 0) := by
    have h1d := summable_dickWeight_rpow hb hα hlam
    refine (Summable.of_nonneg_of_le (fun k0 ↦ by split_ifs <;> positivity)
      (fun k0 ↦ ?_) h1d).mul_left _
    split_ifs with h h0
    · exact absurd h0 h.1
    · rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]; push_cast; ring_nf; exact le_rfl
    · exact le_rfl
    · positivity
  have hsum_kt : Summable fun kt : Fin d → ℕ ↦ (cbcTerm b α γ' kt) ^ lam :=
    summable_cbcTerm_rpow hb hα hlam hγ'
  have heq_tsum : (∑' k : Fin (d + 1) → ℕ,
        if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0) =
      ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
        ∑' k0 : ℕ, if k0 ≠ 0 ∧ b ^ (α * m) ∣ k0
          then (b : ℝ) ^ (-lam * (dickWeight b α k0 : ℝ)) else 0) *
        (∑' kt : Fin d → ℕ, (cbcTerm b α γ' kt) ^ lam) := by
    rw [← e.symm.tsum_eq]
    have hprod_eq : (fun p : ℕ × (Fin d → ℕ) ↦
          if (e.symm p) 0 ≠ 0 ∧ b ^ (α * m) ∣ (e.symm p) 0
          then (cbcTerm b α γ (e.symm p)) ^ lam else 0) =
        fun p : ℕ × (Fin d → ℕ) ↦
          ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
            (if p.1 ≠ 0 ∧ b ^ (α * m) ∣ p.1
              then (b : ℝ) ^ (-lam * (dickWeight b α p.1 : ℝ)) else 0)) *
            (cbcTerm b α γ' p.2) ^ lam := by
      ext ⟨k0, kt⟩
      exact hfactor k0 kt
    have hsum_prod : Summable fun p : ℕ × (Fin d → ℕ) ↦
        ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
          (if p.1 ≠ 0 ∧ b ^ (α * m) ∣ p.1
            then (b : ℝ) ^ (-lam * (dickWeight b α p.1 : ℝ)) else 0)) *
          (cbcTerm b α γ' p.2) ^ lam :=
      Summable.mul_of_nonneg hsum_k0 hsum_kt
        (fun _ ↦ mul_nonneg (Real.rpow_nonneg hcpos _) (by split_ifs <;> positivity))
        (fun kt ↦ Real.rpow_nonneg (cbcTerm_nonneg hb hγ' kt) _)
    rw [hprod_eq, ← hsum_k0.tsum_mul_tsum hsum_kt hsum_prod, tsum_mul_left]
  rw [heq_tsum]
  have hpart_kt : ∑' kt : Fin d → ℕ, (cbcTerm b α γ' kt) ^ lam ≤
      ∑ u' : Finset (Fin d), (γ' u') ^ lam * (cbcRho b α lam) ^ u'.card := by
    have hsum_part : ∀ kt : Fin d → ℕ,
        (cbcTerm b α γ' kt) ^ lam =
          ∑ u' : Finset (Fin d),
            if freqSupport kt = u' then (cbcTerm b α γ' kt) ^ lam else 0 := by
      intro kt
      rw [Finset.sum_ite_eq Finset.univ (freqSupport kt) (fun _ ↦ (cbcTerm b α γ' kt) ^ lam),
        ite_eq_left_iff.2 fun hn ↦ absurd (Finset.mem_univ _) hn]
    have hsum_each : ∀ u' ∈ (Finset.univ : Finset (Finset (Fin d))),
        Summable fun kt : Fin d → ℕ ↦
          if freqSupport kt = u' then (cbcTerm b α γ' kt) ^ lam else 0 := fun u' _ ↦
      Summable.of_nonneg_of_le
        (fun kt ↦ by
          split_ifs <;> [exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ' kt) _; exact le_rfl])
        (fun kt ↦ by
          split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ' kt) _])
        hsum_kt
    calc ∑' kt : Fin d → ℕ, (cbcTerm b α γ' kt) ^ lam
        = ∑' kt : Fin d → ℕ,
            ∑ u' : Finset (Fin d),
              if freqSupport kt = u' then (cbcTerm b α γ' kt) ^ lam else 0 :=
          tsum_congr hsum_part
      _ = ∑ u' : Finset (Fin d),
            ∑' kt : Fin d → ℕ,
              if freqSupport kt = u' then (cbcTerm b α γ' kt) ^ lam else 0 :=
          Summable.tsum_finsetSum hsum_each
      _ ≤ ∑ u' : Finset (Fin d), (γ' u') ^ lam * (cbcRho b α lam) ^ u'.card :=
          Finset.sum_le_sum fun u' _ ↦ tsum_cbcTerm_rpow_of_support_le hb hα hlam hγ' u'
  have h1d_le := tsum_dickWeight_dvd_pow_le (m := m) hb hα hlam
  have hnonneg_kt : 0 ≤ ∑' kt : Fin d → ℕ, (cbcTerm b α γ' kt) ^ lam :=
    tsum_nonneg fun kt ↦ Real.rpow_nonneg (cbcTerm_nonneg hb hγ' kt) _
  calc ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
          ∑' k0 : ℕ, if k0 ≠ 0 ∧ b ^ (α * m) ∣ k0
            then (b : ℝ) ^ (-lam * (dickWeight b α k0 : ℝ)) else 0) *
          (∑' kt : Fin d → ℕ, (cbcTerm b α γ' kt) ^ lam)
      ≤ ((dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ lam *
          ((b : ℝ) ^ (-(m : ℝ)) * dickWeightSum b α lam)) *
          (∑ u' : Finset (Fin d), (γ' u') ^ lam * (cbcRho b α lam) ^ u'.card) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1d_le (Real.rpow_nonneg hcpos _))
          hpart_kt hnonneg_kt (mul_nonneg (Real.rpow_nonneg hcpos _)
            (mul_nonneg (by positivity) (dickWeightSum_pos hb hα hlam).le))
    _ = (b : ℝ) ^ (-(m : ℝ)) *
          ∑ u' : Finset (Fin d),
            (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        dsimp only [γ']
        rw [pow_succ, cbcRho_def]
        ring

/-- Full sum of `(cbcTerm b α γ k) ^ lam` over all `k : Fin (d + 1) → ℕ` with `k 0 ≠ 0` is
bounded by the shifted subset-weight sum. -/
private lemma tsum_cbcTerm_rpow_head_ne_zero_le
    {d b α : ℕ} {γ : Finset (Fin (d + 1)) → ℝ} {lam : ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hlam : 1 / (α : ℝ) < lam) (hγ : ∀ u, 0 ≤ γ u) :
    (∑' k : Fin (d + 1) → ℕ, if k 0 ≠ 0 then (cbcTerm b α γ k) ^ lam else 0) ≤
      ∑ u' : Finset (Fin d),
        (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1) := by
  have h := tsum_cbcTerm_rpow_head_dvd_le (m := 0) hb hα hlam hγ
  simpa using h

/-- Set-indicator wrapper `{k | P k}.indicator f k` avoiding `Decidable` obligations in internal
CBC induction signatures. -/
private noncomputable def dualHeadSum {b d : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    (γ : Finset (Fin (d + 1)) → ℝ) (q : Fin (α * (d + 1)) → (ZMod b)[X]) : ℝ :=
  ∑' k : Fin (d + 1) → ℕ,
    {k | k 0 ≠ 0 ∧ inInterlacedDualLattice α m P q k}.indicator (cbcTerm b α γ) k

private noncomputable def dualFullSum {b s : ℕ} [Fact b.Prime] (α m : ℕ) (P : (ZMod b)[X])
    (γ : Finset (Fin s) → ℝ) (q : Fin (α * s) → (ZMod b)[X]) : ℝ :=
  ∑' k : Fin s → ℕ,
    {k | k ≠ 0 ∧ inInterlacedDualLattice α m P q k}.indicator (cbcTerm b α γ) k

/-- Inductive CBC construction step: given `q_tail : Fin (α * d) → (ZMod b)[X]`, there exists
a block `q_blk : Fin α → (ZMod b)[X]` in the generator set such that for all `λ ∈ (1 / α, 1]`
simultaneously, the marginal `L^1` dual-lattice Walsh sum satisfies the shifted subset bound. -/
private lemma exists_cbc_step {b α m d : ℕ} [hp : Fact b.Prime] (hm : 1 ≤ m) (hα : 2 ≤ α)
    {P : (ZMod b)[X]} (hirr : Irreducible P) (hdeg : P.natDegree = m)
    (γ : Finset (Fin (d + 1)) → ℝ) (hγ : ∀ u, 0 ≤ γ u)
    (q_tail : Fin (α * d) → (ZMod b)[X]) :
    ∃ q_blk : Fin α → (ZMod b)[X],
      (∀ r : Fin α, q_blk r ∈ polyLatticeGenSet b m) ∧
      ∀ lam : ℝ, 1 / (α : ℝ) < lam → lam ≤ 1 →
        (dualHeadSum α m P γ (consBlock q_blk q_tail)) ^ lam ≤
        (2 / (((b ^ m : ℕ) : ℝ) - 1)) *
          ∑ u' : Finset (Fin d),
            (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1) := by
  classical
  have hb : 1 < b := hp.out.one_lt
  have hα1 : 1 ≤ α := by omega
  have : NeZero b := ⟨hp.out.ne_zero⟩
  have hN_gt1 : 1 < b ^ m := Nat.one_lt_pow (by omega) hb
  have hNm1_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((b ^ m : ℕ) : ℝ) := by exact_mod_cast hN_gt1
    linarith
  have hN_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by linarith
  let Gα : Finset (Fin α → (ZMod b)[X]) :=
    Fintype.piFinset fun _ : Fin α ↦ polyLatticeGenSet b m
  have hGα_ne : Gα.Nonempty := by
    obtain ⟨g0, hg0⟩ := polyLatticeGenSet_nonempty hb hm
    exact ⟨fun _ ↦ g0, Fintype.mem_piFinset.2 fun _ ↦ hg0⟩
  have hGα_card : (Gα.card : ℝ) = (((b ^ m : ℕ) : ℝ) - 1) ^ α := by
    have hc : Gα.card = (b ^ m - 1) ^ α := by
      rw [Fintype.card_piFinset, Finset.prod_const, card_polyLatticeGenSet, Finset.card_univ,
        Fintype.card_fin]
    have hsub : ((b ^ m - 1 : ℕ) : ℝ) = ((b ^ m : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b ^ m), Nat.cast_one]
    rw [hc, Nat.cast_pow, hsub]
  let θ : (Fin α → (ZMod b)[X]) → ℝ :=
    fun q_blk ↦ dualHeadSum α m P γ (consBlock q_blk q_tail)
  have hθ_eq : ∀ q_blk : Fin α → (ZMod b)[X], θ q_blk =
      ∑' k : Fin (d + 1) → ℕ,
        if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
        then cbcTerm b α γ k else 0 := fun q_blk ↦ by
    unfold θ dualHeadSum
    refine tsum_congr fun k ↦ ?_
    simp [Set.indicator]
  obtain ⟨q_star, hq_star_mem, hq_star_min⟩ := Finset.exists_min_image Gα θ hGα_ne
  refine ⟨q_star, Fintype.mem_piFinset.1 hq_star_mem, ?_⟩
  intro lam hlam hlam1
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hlam_one : 1 / (α : ℝ) < (1 : ℝ) := by
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < α))]
    exact_mod_cast (by omega : 1 < α)
  have hθ_nonneg : ∀ q_blk, 0 ≤ θ q_blk := fun q_blk ↦ by
    rw [hθ_eq]
    exact tsum_nonneg fun k ↦ by split_ifs <;> [exact cbcTerm_nonneg hb hγ k; exact le_rfl]
  have havg_le :
      (θ q_star) ^ lam ≤ (1 / (Gα.card : ℝ)) * ∑ q_blk ∈ Gα, (θ q_blk) ^ lam := by
    have hcard_pos : (0 : ℝ) < (Gα.card : ℝ) := by
      rw [hGα_card]; exact pow_pos hNm1_pos α
    have hle_sum :
        (Gα.card : ℝ) * (θ q_star) ^ lam ≤ ∑ q_blk ∈ Gα, (θ q_blk) ^ lam := by
      calc (Gα.card : ℝ) * (θ q_star) ^ lam
          = ∑ _ ∈ Gα, (θ q_star) ^ lam := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q_blk ∈ Gα, (θ q_blk) ^ lam :=
            Finset.sum_le_sum fun q_blk hq ↦
              Real.rpow_le_rpow (hθ_nonneg q_star) (hq_star_min q_blk hq) hlampos.le
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hcard_pos]
    exact hle_sum
  have hsum_cbc_1 := summable_cbcTerm_rpow (lam := 1) hb hα1 hlam_one hγ
  have hsum_cbc_lam := summable_cbcTerm_rpow hb hα1 hlam hγ
  have hθ_rpow_le : ∀ q_blk : Fin α → (ZMod b)[X],
      (θ q_blk) ^ lam ≤ ∑' k : Fin (d + 1) → ℕ,
        if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
        then (cbcTerm b α γ k) ^ lam else 0 := by
    intro q_blk
    rw [hθ_eq]
    let f : (Fin (d + 1) → ℕ) → ℝ := fun k ↦
      if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
      then cbcTerm b α γ k else 0
    have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by
      dsimp only [f]; split_ifs <;> [exact cbcTerm_nonneg hb hγ k; exact le_rfl]
    have hf_rpow : ∀ k, (f k) ^ lam =
        if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
        then (cbcTerm b α γ k) ^ lam else 0 := fun k ↦ by
      dsimp only [f]; split_ifs
      · rfl
      · exact Real.zero_rpow hlampos.ne'
    have hf_sum : Summable f :=
      Summable.of_nonneg_of_le hf_nonneg (fun k ↦ by
        dsimp only [f]; split_ifs
        · rw [Real.rpow_one]
        · exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _) hsum_cbc_1
    have hf_rpow_sum : Summable fun k ↦ (f k) ^ lam :=
      Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hf_nonneg k) _) (fun k ↦ by
        rw [hf_rpow k]; split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _) hsum_cbc_lam
    have hsub := rpow_tsum_le_tsum_rpow hf_nonneg hlampos hlam1 hf_sum hf_rpow_sum
    simpa only [hf_rpow] using hsub
  have hsum_term_q : ∀ q_blk ∈ Gα, Summable fun k : Fin (d + 1) → ℕ ↦
      if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
      then (cbcTerm b α γ k) ^ lam else 0 := fun q_blk _ ↦
    Summable.of_nonneg_of_le
      (fun k ↦ by
        split_ifs <;> [exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _; exact le_rfl])
      (fun k ↦ by
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _])
      hsum_cbc_lam
  have hstep_avg : (1 / (Gα.card : ℝ)) * ∑ q_blk ∈ Gα, (θ q_blk) ^ lam ≤
      ∑' k : Fin (d + 1) → ℕ,
        ((1 / (Gα.card : ℝ)) *
          ∑ q_blk ∈ Gα,
            if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
            then (cbcTerm b α γ k) ^ lam else 0) := by
    calc (1 / (Gα.card : ℝ)) * ∑ q_blk ∈ Gα, (θ q_blk) ^ lam
        ≤ (1 / (Gα.card : ℝ)) * ∑ q_blk ∈ Gα,
            ∑' k : Fin (d + 1) → ℕ,
              if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
              then (cbcTerm b α γ k) ^ lam else 0 := by
          gcongr with q_blk _
          exact hθ_rpow_le q_blk
      _ = ∑' k : Fin (d + 1) → ℕ,
            ((1 / (Gα.card : ℝ)) *
              ∑ q_blk ∈ Gα,
                if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
                then (cbcTerm b α γ k) ^ lam else 0) := by
          rw [← Summable.tsum_finsetSum hsum_term_q, ← tsum_mul_left]
  have hpointwise : ∀ k : Fin (d + 1) → ℕ,
      (1 / (Gα.card : ℝ)) *
        (∑ q_blk ∈ Gα,
          if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
          then (cbcTerm b α γ k) ^ lam else 0) ≤
        (if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0) +
        (1 / (((b ^ m : ℕ) : ℝ) - 1)) *
          (if k 0 ≠ 0 then (cbcTerm b α γ k) ^ lam else 0) := by
    intro k
    have hnonneg_t : 0 ≤ (cbcTerm b α γ k) ^ lam := Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _
    by_cases hk0 : k 0 = 0
    · simp [hk0]
    · by_cases hdvd : b ^ (α * m) ∣ k 0
      · have hle1 : (1 / (Gα.card : ℝ)) *
            (∑ q_blk ∈ Gα,
              if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
              then (cbcTerm b α γ k) ^ lam else 0) ≤ (cbcTerm b α γ k) ^ lam := by
          have hcard_pos : (0 : ℝ) < (Gα.card : ℝ) := by
            rw [hGα_card]; exact pow_pos hNm1_pos α
          calc (1 / (Gα.card : ℝ)) *
                (∑ q_blk ∈ Gα,
                  if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
                  then (cbcTerm b α γ k) ^ lam else 0)
              ≤ (1 / (Gα.card : ℝ)) * ∑ _ ∈ Gα, (cbcTerm b α γ k) ^ lam := by
                gcongr with q_blk _
                split_ifs <;> [exact le_rfl; exact hnonneg_t]
            _ = (cbcTerm b α γ k) ^ lam := by
                rw [Finset.sum_const, nsmul_eq_mul]; field_simp
        rw [ite_eq_left_iff.2 fun hn ↦ absurd ⟨hk0, hdvd⟩ hn,
          ite_eq_left_iff.2 fun hn ↦ absurd hk0 hn]
        have h2 : 0 ≤ (1 / (((b ^ m : ℕ) : ℝ) - 1)) * (cbcTerm b α γ k) ^ lam :=
          by positivity
        linarith
      · rw [ite_eq_right_iff.2 fun hp ↦ absurd hp.2 hdvd, zero_add,
          ite_eq_left_iff.2 fun hn ↦ absurd hk0 hn]
        have hc_nz : ∃ r₀ : Fin α, natToPoly b m (deinterlaceNat b α (k 0) r₀) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hdvd ((deinterlaceNat_dvd_pow_iff hb hα1).1 hall)
        have hdual_eq : ∀ q_blk : Fin α → (ZMod b)[X],
            inInterlacedDualLattice α m P (consBlock q_blk q_tail) k ↔
              P ∣ (∑ idx : Fin (α * d),
                    natToPoly b m (deinterlaceMulti b α (Fin.tail k) idx) * q_tail idx) +
                  ∑ r : Fin α, natToPoly b m (deinterlaceNat b α (k 0) r) * q_blk r := by
          intro q_blk
          rw [inInterlacedDualLattice_def]
          have hcons : Fin.cons (k 0) (Fin.tail k) = k := Fin.cons_self_tail k
          have hsum_eq :=
            sum_deinterlaceMulti_consBlock (m := m) hα1 q_blk q_tail (k 0) (Fin.tail k)
          rw [hcons] at hsum_eq
          rw [hsum_eq]
        let S_hit := Gα.filter fun q_blk : Fin α → (ZMod b)[X] ↦
          P ∣ (∑ idx : Fin (α * d),
                natToPoly b m (deinterlaceMulti b α (Fin.tail k) idx) * q_tail idx) +
              ∑ r : Fin α, natToPoly b m (deinterlaceNat b α (k 0) r) * q_blk r
        have hsum_hit : (∑ q_blk ∈ Gα,
              if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
              then (cbcTerm b α γ k) ^ lam else 0) =
            (S_hit.card : ℝ) * (cbcTerm b α γ k) ^ lam := by
          have hcongr : (∑ q_blk ∈ Gα,
                if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
                then (cbcTerm b α γ k) ^ lam else 0) =
              ∑ q_blk ∈ Gα,
                if P ∣ (∑ idx : Fin (α * d),
                      natToPoly b m (deinterlaceMulti b α (Fin.tail k) idx) * q_tail idx) +
                    ∑ r : Fin α, natToPoly b m (deinterlaceNat b α (k 0) r) * q_blk r
                then (cbcTerm b α γ k) ^ lam else 0 := by
            refine Finset.sum_congr rfl fun q_blk _ ↦ ?_
            simp only [hk0, ne_eq, not_false_eq_true, true_and, hdual_eq q_blk]
          rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_hit : S_hit.card ≤ (b ^ m - 1) ^ (α - 1) :=
          card_filter_dvd_block_le hm hirr hdeg _
            (fun r ↦ natToPoly b m (deinterlaceNat b α (k 0) r))
            (fun r ↦ natDegree_natToPoly_lt hm) hc_nz
        have hcard_hitR : (S_hit.card : ℝ) ≤ (((b ^ m : ℕ) : ℝ) - 1) ^ (α - 1) := by
          have hsub : ((b ^ m - 1 : ℕ) : ℝ) = ((b ^ m : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ b ^ m), Nat.cast_one]
          have hcast : (S_hit.card : ℝ) ≤ (((b ^ m - 1 : ℕ) ^ (α - 1) : ℕ) : ℝ) := by
            exact_mod_cast hcard_hit
          rwa [Nat.cast_pow, hsub] at hcast
        rw [hsum_hit, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hnonneg_t
        rw [hGα_card]
        have hpow_split : (((b ^ m : ℕ) : ℝ) - 1) ^ α =
            (((b ^ m : ℕ) : ℝ) - 1) ^ (α - 1) * (((b ^ m : ℕ) : ℝ) - 1) := by
          conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ]
        rw [hpow_split, one_div, inv_mul_eq_div,
          div_le_iff₀ (mul_pos (pow_pos hNm1_pos _) hNm1_pos)]
        calc (S_hit.card : ℝ)
            ≤ (((b ^ m : ℕ) : ℝ) - 1) ^ (α - 1) := hcard_hitR
          _ = 1 / (((b ^ m : ℕ) : ℝ) - 1) *
                ((((b ^ m : ℕ) : ℝ) - 1) ^ (α - 1) * (((b ^ m : ℕ) : ℝ) - 1)) := by
              field_simp
  have hsum_fin : ∀ S : Finset (Fin α → (ZMod b)[X]),
      (∀ q_blk ∈ S, Summable fun k : Fin (d + 1) → ℕ ↦
        if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
        then (cbcTerm b α γ k) ^ lam else 0) →
      Summable fun k : Fin (d + 1) → ℕ ↦
        ∑ q_blk ∈ S,
          if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
          then (cbcTerm b α γ k) ^ lam else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hS
      simp_rw [Finset.sum_insert ha]
      exact (hS a (Finset.mem_insert_self a S)).add
        (ih fun q_blk hq ↦ hS q_blk (Finset.mem_insert_of_mem hq))
  have hsum_lhs : Summable fun k : Fin (d + 1) → ℕ ↦
      (1 / (Gα.card : ℝ)) *
        ∑ q_blk ∈ Gα,
          if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
          then (cbcTerm b α γ k) ^ lam else 0 :=
    (hsum_fin Gα hsum_term_q).mul_left _
  have hsum_rhs1 : Summable fun k : Fin (d + 1) → ℕ ↦
      if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0 :=
    Summable.of_nonneg_of_le
      (fun k ↦ by
        split_ifs <;> [exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _; exact le_rfl])
      (fun k ↦ by
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _])
      hsum_cbc_lam
  have hsum_rhs2 : Summable fun k : Fin (d + 1) → ℕ ↦
      (1 / (((b ^ m : ℕ) : ℝ) - 1)) * (if k 0 ≠ 0 then (cbcTerm b α γ k) ^ lam else 0) :=
    (Summable.of_nonneg_of_le
      (fun k ↦ by
        split_ifs <;> [exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _; exact le_rfl])
      (fun k ↦ by
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _])
      hsum_cbc_lam).mul_left _
  have hb_inv_le : (b : ℝ) ^ (-(m : ℝ)) ≤ 1 / (((b ^ m : ℕ) : ℝ) - 1) := by
    have hrw : (b : ℝ) ^ (-(m : ℝ)) = 1 / ((b ^ m : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by exact_mod_cast hp.out.pos.le), Real.rpow_natCast, one_div]
      push_cast; rfl
    rw [hrw]
    exact one_div_le_one_div_of_le hNm1_pos (by linarith)
  have hS_nonneg : 0 ≤ ∑ u' : Finset (Fin d),
      (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1) :=
    Finset.sum_nonneg fun u' _ ↦ mul_nonneg (Real.rpow_nonneg (hγ _) _)
      (pow_nonneg (cbcRho_pos hb hα1 hlam).le _)
  let S_sub : ℝ := ∑ u' : Finset (Fin d),
    (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1)
  calc (θ q_star) ^ lam
      ≤ (1 / (Gα.card : ℝ)) * ∑ q_blk ∈ Gα, (θ q_blk) ^ lam := havg_le
    _ ≤ ∑' k : Fin (d + 1) → ℕ,
          ((1 / (Gα.card : ℝ)) *
            ∑ q_blk ∈ Gα,
              if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P (consBlock q_blk q_tail) k
              then (cbcTerm b α γ k) ^ lam else 0) := hstep_avg
    _ ≤ ∑' k : Fin (d + 1) → ℕ,
          ((if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0) +
           (1 / (((b ^ m : ℕ) : ℝ) - 1)) *
             (if k 0 ≠ 0 then (cbcTerm b α γ k) ^ lam else 0)) :=
        hsum_lhs.tsum_le_tsum hpointwise (hsum_rhs1.add hsum_rhs2)
    _ = (∑' k : Fin (d + 1) → ℕ,
          if k 0 ≠ 0 ∧ b ^ (α * m) ∣ k 0 then (cbcTerm b α γ k) ^ lam else 0) +
        (1 / (((b ^ m : ℕ) : ℝ) - 1)) *
          (∑' k : Fin (d + 1) → ℕ, if k 0 ≠ 0 then (cbcTerm b α γ k) ^ lam else 0) := by
        rw [hsum_rhs1.tsum_add hsum_rhs2, tsum_mul_left]
    _ ≤ (b : ℝ) ^ (-(m : ℝ)) * S_sub + (1 / (((b ^ m : ℕ) : ℝ) - 1)) * S_sub := by
        refine add_le_add (tsum_cbcTerm_rpow_head_dvd_le hb hα1 hlam hγ) ?_
        gcongr
        exact tsum_cbcTerm_rpow_head_ne_zero_le hb hα1 hlam hγ
    _ ≤ (1 / (((b ^ m : ℕ) : ℝ) - 1)) * S_sub +
        (1 / (((b ^ m : ℕ) : ℝ) - 1)) * S_sub := by
        gcongr
    _ = (2 / (((b ^ m : ℕ) : ℝ) - 1)) * S_sub := by
        ring

/-- Full CBC induction over dimension `s`: for any irreducible `P` of degree `m ≥ 1` and
weights `γ : Finset (Fin s) → ℝ`, there exists a generator vector `q` whose `L^1` dual-lattice
Walsh sum satisfies the universal bound simultaneously for all `λ ∈ (1 / α, 1]`. -/
private lemma exists_cbc_genVec {b α m : ℕ} [hp : Fact b.Prime] (hm : 1 ≤ m) (hα : 2 ≤ α)
    {P : (ZMod b)[X]} (hirr : Irreducible P) (hdeg : P.natDegree = m) :
    ∀ (s : ℕ) (γ : Finset (Fin s) → ℝ), (∀ u, 0 ≤ γ u) →
      ∃ q : Fin (α * s) → (ZMod b)[X],
        (∀ idx : Fin (α * s), q idx ∈ polyLatticeGenSet b m) ∧
        ∀ lam : ℝ, 1 / (α : ℝ) < lam → lam ≤ 1 →
          (dualFullSum α m P γ q) ^ lam ≤
          (2 / (((b ^ m : ℕ) : ℝ) - 1)) *
            ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
              (γ u) ^ lam * (cbcRho b α lam) ^ u.card
  | 0, γ, _ => by
    classical
    refine ⟨Fin.elim0, fun idx ↦ Fin.elim0 idx, fun lam hlam _ ↦ ?_⟩
    have hlampos : 0 < lam := lt_trans (by positivity) hlam
    have hzero : dualFullSum α m P γ (Fin.elim0 : Fin (α * 0) → (ZMod b)[X]) = 0 := by
      unfold dualFullSum
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      have hk0 : k = 0 := Subsingleton.elim k 0
      simp [hk0]
    have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
      ext u
      simp [Finset.eq_empty_of_isEmpty u]
    rw [hzero, Real.zero_rpow hlampos.ne', hemp, Finset.sum_empty, mul_zero]
  | d + 1, γ, hγ => by
    classical
    have hb : 1 < b := hp.out.one_lt
    have hα1 : 1 ≤ α := by omega
    let γ_tail : Finset (Fin d) → ℝ := fun u' ↦ γ (u'.map (Fin.succEmb d))
    have hγ_tail : ∀ u', 0 ≤ γ_tail u' := fun u' ↦ hγ _
    obtain ⟨q_tail, hq_tail_mem, hq_tail_bd⟩ :=
      exists_cbc_genVec hm hα hirr hdeg d γ_tail hγ_tail
    obtain ⟨q_blk, hq_blk_mem, hq_blk_bd⟩ :=
      exists_cbc_step hm hα hirr hdeg γ hγ q_tail
    let q : Fin (α * (d + 1)) → (ZMod b)[X] := consBlock q_blk q_tail
    refine ⟨q, fun idx ↦ ?_, fun lam hlam hlam1 ↦ ?_⟩
    · dsimp only [q, consBlock]
      split_ifs with h
      · exact hq_blk_mem _
      · exact hq_tail_mem _
    · have hlampos : 0 < lam := lt_trans (by positivity) hlam
      have hlam_one : 1 / (α : ℝ) < (1 : ℝ) := by
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < α))]
        exact_mod_cast (by omega : 1 < α)
      have hsum_cbc_1 := summable_cbcTerm_rpow (lam := 1) hb hα1 hlam_one hγ
      have hsum_head : Summable fun k : Fin (d + 1) → ℕ ↦
          if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0 :=
        Summable.of_nonneg_of_le
          (fun k ↦ by split_ifs <;> [exact cbcTerm_nonneg hb hγ k; exact le_rfl])
          (fun k ↦ by
            split_ifs
            · rw [Real.rpow_one]
            · exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _) hsum_cbc_1
      have hsum_tail_part : Summable fun k : Fin (d + 1) → ℕ ↦
          if k 0 = 0 ∧ k ≠ 0 ∧ inInterlacedDualLattice α m P q k
          then cbcTerm b α γ k else 0 :=
        Summable.of_nonneg_of_le
          (fun k ↦ by split_ifs <;> [exact cbcTerm_nonneg hb hγ k; exact le_rfl])
          (fun k ↦ by
            split_ifs
            · rw [Real.rpow_one]
            · exact Real.rpow_nonneg (cbcTerm_nonneg hb hγ k) _) hsum_cbc_1
      have hsplit_k : ∀ k : Fin (d + 1) → ℕ,
          {k | k ≠ 0 ∧ inInterlacedDualLattice α m P q k}.indicator (cbcTerm b α γ) k =
            (if k 0 ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0) +
            (if k 0 = 0 ∧ k ≠ 0 ∧ inInterlacedDualLattice α m P q k
             then cbcTerm b α γ k else 0) := by
        intro k
        by_cases hk0 : k 0 = 0
        · simp [Set.indicator, hk0]
        · have hkne : k ≠ 0 := fun h ↦ hk0 (by simp [h])
          simp [Set.indicator, hk0, hkne]
      have htsum_split : dualFullSum α m P γ q =
          dualHeadSum α m P γ q + dualFullSum α m P γ_tail q_tail := by
        unfold dualFullSum dualHeadSum
        simp_rw [hsplit_k]
        rw [hsum_head.tsum_add hsum_tail_part]
        congr 1
        · refine tsum_congr fun k ↦ ?_
          simp [Set.indicator]
        · let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
            { toFun := fun k ↦ (k 0, Fin.tail k)
              invFun := fun p ↦ Fin.cons p.1 p.2
              left_inv := fun k ↦ Fin.cons_self_tail k
              right_inv := fun p ↦ by ext <;> simp }
          rw [← e.symm.tsum_eq]
          let emb : (Fin d → ℕ) → ℕ × (Fin d → ℕ) := fun kt ↦ (0, kt)
          have hemb_inj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).2
          have hsupp_sub : Function.support (fun p : ℕ × (Fin d → ℕ) ↦
              if (e.symm p) 0 = 0 ∧ e.symm p ≠ 0 ∧ inInterlacedDualLattice α m P q (e.symm p)
              then cbcTerm b α γ (e.symm p) else 0) ⊆ Set.range emb := by
            intro ⟨k0, kt⟩ hp
            simp only [Function.mem_support, ne_eq] at hp
            have hk0 : k0 = 0 := by
              by_contra hne
              exact hp (by simp [e, hne])
            exact ⟨kt, by simp [emb, hk0]⟩
          rw [← hemb_inj.tsum_eq hsupp_sub]
          refine tsum_congr fun kt ↦ ?_
          have hkne : Fin.cons 0 kt ≠ (0 : Fin (d + 1) → ℕ) ↔ kt ≠ 0 := by
            constructor
            · intro h h0; exact h (by ext i; refine Fin.cases rfl (fun j ↦ by simp [h0]) i)
            · intro h h0; exact h (by ext j; have := congrFun h0 j.succ; simpa using this)
          have hdual : inInterlacedDualLattice α m P q (Fin.cons 0 kt) ↔
              inInterlacedDualLattice α m P q_tail kt := by
            rw [inInterlacedDualLattice_def, inInterlacedDualLattice_def]
            dsimp only [q]
            rw [sum_deinterlaceMulti_consBlock hα1 q_blk q_tail 0 kt]
            simp
          have hsupp : freqSupport (Fin.cons 0 kt) = (freqSupport kt).map (Fin.succEmb d) := by
            ext i; refine Fin.cases (by simp [mem_freqSupport]) (fun j ↦ by
              simp [mem_freqSupport]) i
          have hterm_eq : cbcTerm b α γ (Fin.cons 0 kt) = cbcTerm b α γ_tail kt := by
            unfold cbcTerm
            rw [hsupp, Finset.card_map]
            dsimp only [γ_tail]
            rw [dickWeightMulti_cons, dickWeight_zero_right, zero_add]
          simp only [e, emb, Equiv.coe_fn_symm_mk, Fin.cons_zero, true_and, hkne, hdual, hterm_eq,
            Set.indicator, Set.mem_ofPred_eq]
          split_ifs <;> rfl
      have hA_nonneg : 0 ≤ dualHeadSum α m P γ q :=
        tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ cbcTerm_nonneg hb hγ _) k
      have hB_nonneg : 0 ≤ dualFullSum α m P γ_tail q_tail :=
        tsum_nonneg fun kt ↦ Set.indicator_nonneg (fun _ _ ↦ cbcTerm_nonneg hb hγ_tail _) kt
      have hrpow_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          (x + y) ^ lam ≤ x ^ lam + y ^ lam := by
        intro x y hx hy
        have h := rpow_sum_le_sum_rpow (Finset.univ : Finset (Fin 2))
          (f := ![x, y]) (fun i _ ↦ by fin_cases i <;> assumption) hlampos hlam1
        simpa [Fin.sum_univ_two] using h
      have hpart_subsets :
          (∑ u' : Finset (Fin d),
              (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam * (cbcRho b α lam) ^ (u'.card + 1)) +
          (∑ u' ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
              (γ_tail u') ^ lam * (cbcRho b α lam) ^ u'.card) =
          ∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            (γ u) ^ lam * (cbcRho b α lam) ^ u.card := by
        let S := (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅
        have hsplit_S : S = S.filter (fun u ↦ (0 : Fin (d + 1)) ∈ u) ∪
            S.filter (fun u ↦ (0 : Fin (d + 1)) ∉ u) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint (S.filter (fun u ↦ (0 : Fin (d + 1)) ∈ u))
            (S.filter (fun u ↦ (0 : Fin (d + 1)) ∉ u)) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
        rw [show (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅ = S from rfl,
          hsplit_S, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_nbij (fun u' : Finset (Fin d) ↦ insert 0 (u'.map (Fin.succEmb d)))
            ?_ ?_ ?_ ?_
          · intro u' _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_erase.2 ⟨Finset.insert_ne_empty _ _, Finset.mem_univ _⟩,
              Finset.mem_insert_self _ _⟩
          · intro u₁ _ u₂ _ heq
            ext j
            have hmem := Finset.ext_iff.1 heq j.succ
            simpa using hmem
          · intro u hu
            rw [Finset.mem_coe, Finset.mem_filter] at hu
            refine ⟨u.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, ?_⟩
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [hu.2]
            · simp [Finset.mem_preimage]
          · intro u' _
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
        · refine Finset.sum_nbij (fun u' : Finset (Fin d) ↦ u'.map (Fin.succEmb d))
            ?_ ?_ ?_ ?_
          · intro u' hu'
            rw [Finset.mem_erase] at hu'
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_erase.2 ⟨by simpa using hu'.1, Finset.mem_univ _⟩, by simp⟩
          · intro u₁ _ u₂ _ heq
            ext j
            have hmem := Finset.ext_iff.1 heq j.succ
            simpa using hmem
          · intro u hu
            rw [Finset.mem_coe, Finset.mem_filter] at hu
            have hu_ne : u ≠ ∅ := (Finset.mem_erase.1 hu.1).1
            refine ⟨u.preimage Fin.succ (Fin.succ_injective d).injOn, ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro hemp
              apply hu_ne
              ext i
              refine Fin.cases (by simp [hu.2]) (fun j ↦ ?_) i
              have := Finset.ext_iff.1 hemp j
              simpa [Finset.mem_preimage] using this
            · ext i
              refine Fin.cases (by simp [hu.2]) (fun j ↦ by simp [Finset.mem_preimage]) i
          · intro u' _
            rw [Finset.card_map]
      calc (dualFullSum α m P γ q) ^ lam
          ≤ (dualHeadSum α m P γ q) ^ lam + (dualFullSum α m P γ_tail q_tail) ^ lam := by
            rw [htsum_split]; exact hrpow_add _ _ hA_nonneg hB_nonneg
        _ ≤ (2 / (((b ^ m : ℕ) : ℝ) - 1)) *
              (∑ u' : Finset (Fin d),
                (γ (insert 0 (u'.map (Fin.succEmb d)))) ^ lam *
                  (cbcRho b α lam) ^ (u'.card + 1)) +
            (2 / (((b ^ m : ℕ) : ℝ) - 1)) *
              (∑ u' ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
                (γ_tail u') ^ lam * (cbcRho b α lam) ^ u'.card) :=
            add_le_add (hq_blk_bd lam hlam hlam1) (hq_tail_bd lam hlam hlam1)
        _ = (2 / (((b ^ m : ℕ) : ℝ) - 1)) *
              ∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
                (γ u) ^ lam * (cbcRho b α lam) ^ u.card := by
            rw [← mul_add, hpart_subsets]

/-! ### Main Theorem: Higher-order QMC CBC error bound -/

/-- Higher-order QMC Component-By-Component (CBC) existence and error bound
(Dick, Kuo, Le Gia, Nuyens, and Schwab 2014):
for any prime base `b`, `m ≥ 1` (`N = b ^ m` points), interlacing order `α ≥ 2`, dimension `s`,
and positive weights `γ : Finset (Fin s) → ℝ`, there exist a monic irreducible polynomial `P`
of degree `m` over `ZMod b` and a CBC-constructed generating vector `q ∈ 𝒢_{b, m}^{α s}` such
that simultaneously for every mixed `C^α` function `F`, every `1 ≤ q_int ≤ ∞`, and every
`λ ∈ (1 / α, 1]`, the quadrature error is bounded by
`((2 / (b ^ m - 1)) * ∑_{∅ ≠ u ⊆ Fin s} γ_u ^ λ * ρ_{α, b}(λ) ^ |u|) ^ (1 / λ) *`
`‖F‖_{s, α, γ, q_int, ∞}`. -/
theorem exists_interlacedPolyLattice_ho_qmc_error {b α m s : ℕ} [hp : Fact b.Prime]
    (hm : 1 ≤ m) (hα : 2 ≤ α) (γ : Finset (Fin s) → ℝ) (hγ : ∀ u, 0 < γ u) :
    ∃ (P : (ZMod b)[X]) (q : Fin (α * s) → (ZMod b)[X]),
      P.Monic ∧ Irreducible P ∧ P.natDegree = m ∧
      (∀ idx : Fin (α * s), q idx ∈ polyLatticeGenSet b m) ∧
      ∀ (F : (Fin s → ℝ) → ℝ), IsMixedSmooth α F →
        ∀ (q_int : ℝ≥0∞), 1 ≤ q_int →
          ∀ (lam : ℝ), 1 / (α : ℝ) < lam → lam ≤ 1 →
            |interlacedQMC α m P q F - ∫ x in unitCube s, F x| ≤
              ((2 / (((b ^ m : ℕ) : ℝ) - 1)) *
                ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
                  (γ u) ^ lam * (cbcRho b α lam) ^ u.card) ^ (1 / lam) *
                sobolevNorm α γ q_int F := by
  classical
  have hb : 1 < b := hp.out.one_lt
  have hα1 : 1 ≤ α := by omega
  obtain ⟨P, hP_monic, hP_irr, hP_deg⟩ := exists_irreducible_zmod_natDegree b m hm
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  obtain ⟨q, hq_mem, hq_bd⟩ :=
    exists_cbc_genVec hm hα hP_irr hP_deg s γ (fun u ↦ (hγ u).le)
  refine ⟨P, q, hP_monic, hP_irr, hP_deg, hq_mem, fun F hF q_int hq_int lam hlam hlam1 ↦ ?_⟩
  have hlampos : 0 < lam := lt_trans (by positivity) hlam
  have hlam_one : 1 / (α : ℝ) < (1 : ℝ) := by
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < α))]
    exact_mod_cast (by omega : 1 < α)
  have herr_tsum := interlacedQMC_error_eq_tsum hα hP_ne hP_deg q hF
  have hsum_norm := summable_norm_walshCoeffMulti hb hα hF
  have hsum_err : Summable fun k : Fin s → ℕ ↦
      if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0 :=
    Summable.of_norm_bounded hsum_norm fun k ↦ by split_ifs <;> simp
  have hsum_cbc_1 := summable_cbcTerm_rpow (lam := 1) hb hα1 hlam_one (fun u ↦ (hγ u).le)
  have hsum_B : Summable fun k : Fin s → ℕ ↦
      if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0 :=
    Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact cbcTerm_nonneg hb (fun u ↦ (hγ u).le) k; exact le_rfl])
      (fun k ↦ by
        split_ifs
        · rw [Real.rpow_one]
        · exact Real.rpow_nonneg (cbcTerm_nonneg hb (fun u ↦ (hγ u).le) k) _) hsum_cbc_1
  have hB_eq : (∑' k : Fin s → ℕ,
        if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0) =
      dualFullSum α m P γ q := by
    unfold dualFullSum
    exact tsum_congr fun k ↦ by simp [Set.indicator]
  have hB_nonneg : 0 ≤ dualFullSum α m P γ q :=
    tsum_nonneg fun k ↦
      Set.indicator_nonneg (fun _ _ ↦ cbcTerm_nonneg hb (fun u ↦ (hγ u).le) _) k
  have hnorm_err : |interlacedQMC α m P q F - ∫ x in unitCube s, F x| ≤
      dualFullSum α m P γ q * sobolevNorm α γ q_int F := by
    have habs_eq : |interlacedQMC α m P q F - ∫ x in unitCube s, F x| =
        ‖((interlacedQMC α m P q F - ∫ x in unitCube s, F x : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_eq, herr_tsum, ← hB_eq]
    calc ‖∑' k : Fin s → ℕ,
            if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then walshCoeffMulti b k F else 0‖
        ≤ ∑' k : Fin s → ℕ,
            ‖if k ≠ 0 ∧ inInterlacedDualLattice α m P q k
             then walshCoeffMulti b k F else 0‖ :=
          norm_tsum_le_tsum_norm hsum_err.norm
      _ ≤ ∑' k : Fin s → ℕ,
            (if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0) *
              sobolevNorm α γ q_int F := by
          refine hsum_err.norm.tsum_le_tsum (fun k ↦ ?_) (hsum_B.mul_right _)
          split_ifs
          · exact norm_walshCoeffMulti_le_sobolevNorm hb hα1 hγ hq_int k hF
          · simp
      _ = (∑' k : Fin s → ℕ,
            if k ≠ 0 ∧ inInterlacedDualLattice α m P q k then cbcTerm b α γ k else 0) *
            sobolevNorm α γ q_int F := tsum_mul_right
  have hB_le : dualFullSum α m P γ q ≤
      ((2 / (((b ^ m : ℕ) : ℝ) - 1)) *
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          (γ u) ^ lam * (cbcRho b α lam) ^ u.card) ^ (1 / lam) := by
    have hpow := hq_bd lam hlam hlam1
    calc dualFullSum α m P γ q
        = ((dualFullSum α m P γ q) ^ lam) ^ (1 / lam) := by
          rw [← Real.rpow_mul hB_nonneg, mul_one_div_cancel hlampos.ne', Real.rpow_one]
      _ ≤ ((2 / (((b ^ m : ℕ) : ℝ) - 1)) *
            ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
              (γ u) ^ lam * (cbcRho b α lam) ^ u.card) ^ (1 / lam) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB_nonneg _) hpow (by positivity)
  exact hnorm_err.trans (mul_le_mul_of_nonneg_right hB_le
    (sobolevNorm_nonneg (fun u ↦ (hγ u).le) hF))

/-- Non-vacuity witness: base-`2`, order-`2`, `2 ^ 2 = 4`-point interlaced polynomial lattice
rule in dimension `1` with unit weights achieves the CBC error bound on `x ↦ 1`. -/
theorem exists_interlacedPolyLattice_ho_qmc_error_base2_witness :
    ∃ (P : (ZMod 2)[X]) (q : Fin (2 * 1) → (ZMod 2)[X]),
      P.Monic ∧ Irreducible P ∧ P.natDegree = 2 ∧
      (∀ idx : Fin (2 * 1), q idx ∈ polyLatticeGenSet 2 2) ∧
      |interlacedQMC 2 2 P q (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) -
          ∫ _ in unitCube 1, (1 : ℝ)| ≤
        ((2 / (((2 ^ 2 : ℕ) : ℝ) - 1)) *
          ∑ u ∈ (Finset.univ : Finset (Finset (Fin 1))).erase ∅,
            (1 : ℝ) ^ (1 : ℝ) * (cbcRho 2 2 1) ^ u.card) ^ (1 / (1 : ℝ)) *
          sobolevNorm 2 (fun _ ↦ (1 : ℝ)) ⊤ (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) := by
  obtain ⟨P, q, hmon, hirr, hdeg, hq, herr⟩ :=
    exists_interlacedPolyLattice_ho_qmc_error (b := 2) (α := 2) (m := 2) (s := 1)
      (by omega) (by omega) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  exact ⟨P, q, hmon, hirr, hdeg, hq,
    herr _ (isMixedSmooth_const 2 1) ⊤ le_top 1 (by norm_num) le_rfl⟩

end QMC
