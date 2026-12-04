module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.DualLattice
public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Topological Spectrum, Edge Congruence Systems, and Lipman-Cone Möbius Inversion

For a weighted dual resolution graph `G : ResolutionGraph ι`, this module defines the topological
spectra `topSpectrumIcoQ`, `topSpectrumIco`, and `topSpectrumIcc`, proves the edge congruence
criterion, the jumping-multiplicity formula, Lipman-cone Möbius inversion, and nonnegativity plus
conjugate-pair constancy for the untwisted spectrum `G.topSpectrumIcc F 0`.
-/
@[expose] public section
namespace AlgebraicGeometry.ResolutionGraph
section ReducedCycleSum
variable {ι : Type*} [DecidableEq ι]
theorem reducedCycle_eq_sum_basisCycle (B : Finset ι) :
    reducedCycle B = ∑ v ∈ B, basisCycle v := by
  ext i; simp [reducedCycle_apply, Finset.sum_apply, basisCycle_apply, Finset.sum_ite_eq]
theorem ofCycle_reducedCycle_eq_sum (B : Finset ι) :
    ofCycle (reducedCycle B) = ∑ v ∈ B, ofCycle (basisCycle v) := by
  rw [reducedCycle_eq_sum_basisCycle]; exact map_sum (ofCycleHom ι) _ _
end ReducedCycleSum
section ReducedCycleEuler
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Weighted number of edges induced on `B : Finset ι`, counting each unordered pair `{u, v} ⊆ B`
(`u ≠ v`) with multiplicity `G.interMatrix u v`. -/
def edgeWeightSum (G : ResolutionGraph ι) (B : Finset ι) : ℤ :=
  (∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v) / 2
theorem edgeWeightSum_def (G : ResolutionGraph ι) (B : Finset ι) :
    G.edgeWeightSum B = (∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v) / 2 := rfl
/-- Exact doubled Euler-characteristic formula for the reduced cycle `reducedCycle B`. -/
theorem two_mul_cycleEuler_reducedCycle (G : ResolutionGraph ι) (B : Finset ι) :
    2 * G.cycleEuler (reducedCycle B) = 2 * (B.card : ℤ) - 2 * (∑ v ∈ B, (G.genus v : ℤ)) -
        ∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v := by
  rw [G.two_mul_cycleEuler, inter_def, canonicalInter_def]
  have hinter : (∑ i : ι, ∑ j : ι, reducedCycle B i * G.interMatrix i j * reducedCycle B j) =
    (∑ v ∈ B, G.interMatrix v v) + ∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v := by
    have h1 : (∑ i : ι, ∑ j : ι, reducedCycle B i * G.interMatrix i j * reducedCycle B j) =
        ∑ v ∈ B, ∑ u ∈ B, G.interMatrix u v := by
      rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ B)
        (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hv])]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ B) (fun u _ hu ↦ by simp [hu])]
      exact Finset.sum_congr rfl fun u hu ↦ by simp [hu, hv]
    rw [h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← Finset.add_sum_erase _ _ hv]; congr 1
    rw [← Finset.sum_subset (Finset.erase_subset v B) fun u hu hnot ↦ by
      have : u = v := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hu⟩)
      simp [this]]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
  have hcan : (∑ i : ι, reducedCycle B i * (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2)) =
      -(∑ v ∈ B, G.interMatrix v v) + 2 * (∑ v ∈ B, (G.genus v : ℤ)) - 2 * (B.card : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ B) (fun v _ hv ↦ by simp [hv])]
    rw [show (∑ v ∈ B, reducedCycle B v * (-G.interMatrix v v + 2 * (G.genus v : ℤ) - 2)) =
        ∑ v ∈ B, (-G.interMatrix v v + 2 * (G.genus v : ℤ) - 2) from
      Finset.sum_congr rfl fun v hv ↦ by simp [hv]]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const]; ring
  rw [hinter, hcan]; ring
/-- The off-diagonal intersection sum over any `B : Finset ι` is even. -/
theorem two_dvd_sum_offDiag_interMatrix (G : ResolutionGraph ι) (B : Finset ι) :
    2 ∣ ∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v :=
  ⟨(B.card : ℤ) - (∑ v ∈ B, (G.genus v : ℤ)) - G.cycleEuler (reducedCycle B),
    by linarith [G.two_mul_cycleEuler_reducedCycle B]⟩
/-- Exact untotalized identity `2 * G.edgeWeightSum B = ∑ v ∈ B, ∑ u ∈ B, ...`. -/
theorem two_mul_edgeWeightSum (G : ResolutionGraph ι) (B : Finset ι) :
    2 * G.edgeWeightSum B = ∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v :=
  Int.mul_ediv_cancel' (G.two_dvd_sum_offDiag_interMatrix B)
theorem edgeWeightSum_nonneg (G : ResolutionGraph ι) (B : Finset ι) : 0 ≤ G.edgeWeightSum B := by
  have h2 := G.two_mul_edgeWeightSum B
  have hsum : 0 ≤ ∑ v ∈ B, ∑ u ∈ B, if u = v then 0 else G.interMatrix u v :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ by
      split_ifs with huv <;> [exact le_rfl; exact G.interMatrix_offDiag_nonneg u v huv]
  omega
@[simp] theorem edgeWeightSum_empty (G : ResolutionGraph ι) : G.edgeWeightSum ∅ = 0 := by
  simp [edgeWeightSum_def]
@[simp] theorem edgeWeightSum_singleton (G : ResolutionGraph ι) (v : ι) :
    G.edgeWeightSum {v} = 0 := by simp [edgeWeightSum_def]
/-- Combinatorial Euler-characteristic formula for any reduced cycle `reducedCycle B`: `χ(D_B) =
|B| - ∑_{v ∈ B} g_v - ∑_{e = {u, v} ⊂ B} (E_u · E_v)`. -/
theorem cycleEuler_reducedCycle (G : ResolutionGraph ι) (B : Finset ι) : G.cycleEuler
    (reducedCycle B) = (B.card : ℤ) - (∑ v ∈ B, (G.genus v : ℤ)) - G.edgeWeightSum B := by
  linarith [G.two_mul_cycleEuler_reducedCycle B, G.two_mul_edgeWeightSum B]
end ReducedCycleEuler
/-- Solution predicate for the edge congruence system `β_v = {(m_v / m_e) * γ}`, `β_w = {(m_w /
m_e) * γ}` with `γ ∈ [0, 1)` and `m_e = gcd(m_v, m_w)`. -/
def IsEdgeSpecSol (m_v m_w : ℕ) (β_v β_w γ : ℚ) : Prop := 0 ≤ γ ∧ γ < 1 ∧
    β_v = Int.fract (((m_v / Nat.gcd m_v m_w : ℕ) : ℚ) * γ) ∧
    β_w = Int.fract (((m_w / Nat.gcd m_v m_w : ℕ) : ℚ) * γ)
@[simp, grind =] theorem isEdgeSpecSol_iff (m_v m_w : ℕ) (β_v β_w γ : ℚ) :
    IsEdgeSpecSol m_v m_w β_v β_w γ ↔ 0 ≤ γ ∧ γ < 1 ∧
        β_v = Int.fract (((m_v / Nat.gcd m_v m_w : ℕ) : ℚ) * γ) ∧
        β_w = Int.fract (((m_w / Nat.gcd m_v m_w : ℕ) : ℚ) * γ) := Iff.rfl
/-- Symmetry of the edge congruence system under swapping endpoints `(v, w)`. -/
theorem isEdgeSpecSol_comm (m_v m_w : ℕ) (β_v β_w γ : ℚ) :
    IsEdgeSpecSol m_v m_w β_v β_w γ ↔ IsEdgeSpecSol m_w m_v β_w β_v γ := by
  simp only [isEdgeSpecSol_iff, Nat.gcd_comm m_v m_w]; tauto
/-- Uniqueness of a solution `γ ∈ [0, 1)` to the edge congruence system whenever `0 < m_v ∨ 0 <
m_w`. -/
theorem edgeSpecSol_unique {m_v m_w : ℕ} (hm : 0 < m_v ∨ 0 < m_w) {β_v β_w γ₁ γ₂ : ℚ}
    (h₁ : IsEdgeSpecSol m_v m_w β_v β_w γ₁) (h₂ : IsEdgeSpecSol m_v m_w β_v β_w γ₂) : γ₁ = γ₂ := by
  have hd_pos : 0 < Nat.gcd m_v m_w :=
    hm.elim (Nat.gcd_pos_of_pos_left m_w) (Nat.gcd_pos_of_pos_right m_v)
  set a : ℕ := m_v / Nat.gcd m_v m_w; set b : ℕ := m_w / Nat.gcd m_v m_w
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
  have hbez : (1 : ℚ) = (a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ) := by
    have hz : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a b
    exact_mod_cast hz
  have ha_int : (a : ℚ) * (γ₁ - γ₂) = ((⌊(a : ℚ) * γ₁⌋ - ⌊(a : ℚ) * γ₂⌋ : ℤ) : ℚ) := by
    have hfr := h₁.2.2.1.symm.trans h₂.2.2.1; simp only [Int.fract] at hfr; push_cast; linarith
  have hb_int : (b : ℚ) * (γ₁ - γ₂) = ((⌊(b : ℚ) * γ₁⌋ - ⌊(b : ℚ) * γ₂⌋ : ℤ) : ℚ) := by
    have hfr := h₁.2.2.2.symm.trans h₂.2.2.2; simp only [Int.fract] at hfr; push_cast; linarith
  let k : ℤ := Nat.gcdA a b * (⌊(a : ℚ) * γ₁⌋ - ⌊(a : ℚ) * γ₂⌋) +
      Nat.gcdB a b * (⌊(b : ℚ) * γ₁⌋ - ⌊(b : ℚ) * γ₂⌋)
  have hdiff : γ₁ - γ₂ = (k : ℚ) := by
    calc γ₁ - γ₂ = ((a : ℚ) * (Nat.gcdA a b : ℚ) + (b : ℚ) * (Nat.gcdB a b : ℚ)) * (γ₁ - γ₂) := by
          rw [← hbez, one_mul]
      _ = (Nat.gcdA a b : ℚ) * ((a : ℚ) * (γ₁ - γ₂)) +
            (Nat.gcdB a b : ℚ) * ((b : ℚ) * (γ₁ - γ₂)) := by ring
      _ = (k : ℚ) := by rw [ha_int, hb_int]; simp [k]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k :=
      (Int.cast_lt (R := ℚ)).mp (by push_cast; linarith [h₁.1, h₂.2.1, hdiff])
    have h2 : k < 1 := (Int.cast_lt (R := ℚ)).mp (by push_cast; linarith [h₁.2.1, h₂.1, hdiff])
    omega
  rw [hk0, Int.cast_zero] at hdiff; linarith
/-- Uniqueness of the natural index `s` realizing `((s : ℚ) + β) / m = c` when `0 < m`. -/
theorem vertexSpec_nat_unique {m : ℕ} (hm : 0 < m) {β : ℚ} {s₁ s₂ : ℕ}
    (heq : ((s₁ : ℚ) + β) / (m : ℚ) = ((s₂ : ℚ) + β) / (m : ℚ)) : s₁ = s₂ := by
  have hmul := (div_left_inj₀ (Nat.cast_ne_zero.mpr hm.ne')).mp heq
  exact Nat.cast_injective (by linarith : (s₁ : ℚ) = (s₂ : ℚ))
/-- Uniqueness of `(γ, s_e)` with `γ ∈ [0, 1)` realizing `(γ + s_e) / d = c` when `0 < d`. -/
theorem edgeSpecSol_pair_unique {d : ℕ} (hd : 0 < d) {γ₁ γ₂ : ℚ} {s₁ s₂ : ℕ} (hγ₁0 : 0 ≤ γ₁)
    (hγ₁1 : γ₁ < 1) (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1)
    (heq : (γ₁ + (s₁ : ℚ)) / (d : ℚ) = (γ₂ + (s₂ : ℚ)) / (d : ℚ)) : γ₁ = γ₂ ∧ s₁ = s₂ := by
  have hsum := (div_left_inj₀ (Nat.cast_ne_zero.mpr hd.ne')).mp heq
  have hfl₁ : ⌊γ₁ + (s₁ : ℚ)⌋ = (s₁ : ℤ) := by
    rw [Int.floor_add_natCast, Int.floor_eq_zero_iff.mpr ⟨hγ₁0, hγ₁1⟩, zero_add]
  have hfl₂ : ⌊γ₂ + (s₂ : ℚ)⌋ = (s₂ : ℤ) := by
    rw [Int.floor_add_natCast, Int.floor_eq_zero_iff.mpr ⟨hγ₂0, hγ₂1⟩, zero_add]
  have hs : s₁ = s₂ := Int.natCast_inj.mp (by rw [← hfl₁, ← hfl₂, hsum])
  exact ⟨by subst hs; linarith, hs⟩
/-- Edge-system equivalence: for `c ∈ [0, 1)`, `0 < m_v`, `0 < m_w`, and `β_v, β_w ∈ [0, 1)`, `c`
is an edge spectral exponent `(γ + s_e) / gcd(m_v, m_w)` if and only if `c` is a vertex spectral
exponent for both endpoints `v` and `w`. -/
theorem edgeSpecSol_iff_vertexSpec {m_v m_w : ℕ} (hm_v : 0 < m_v) (hm_w : 0 < m_w) {β_v β_w c : ℚ}
    (hβ_v0 : 0 ≤ β_v) (hβ_v1 : β_v < 1) (hβ_w0 : 0 ≤ β_w) (hβ_w1 : β_w < 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    (∃ γ : ℚ, ∃ s_e : ℕ, IsEdgeSpecSol m_v m_w β_v β_w γ ∧ s_e < Nat.gcd m_v m_w ∧ (γ + (s_e : ℚ))
      / (Nat.gcd m_v m_w : ℚ) = c)
    ↔ (∃ s_v : ℕ, s_v < m_v ∧ ((s_v : ℚ) + β_v) / (m_v : ℚ) = c) ∧
    (∃ s_w : ℕ, s_w < m_w ∧ ((s_w : ℚ) + β_w) / (m_w : ℚ) = c) := by
  set d : ℕ := Nat.gcd m_v m_w; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m_w hm_v
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set a : ℕ := m_v / d; set b : ℕ := m_w / d
  have ha_mulQ : (a : ℚ) * (d : ℚ) = (m_v : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m_v m_w)
  have hb_mulQ : (b : ℚ) * (d : ℚ) = (m_w : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m_v m_w)
  constructor
  · rintro ⟨γ, s_e, hγ, _, hc⟩
    have hcd : c * (d : ℚ) = γ + (s_e : ℚ) := by rw [← hc, div_mul_cancel₀ _ hd0]
    have hstep : ∀ {m k : ℕ} {β : ℚ}, 0 < m → (k : ℚ) * (d : ℚ) = (m : ℚ) →
        β = Int.fract ((k : ℚ) * γ) → ∃ s : ℕ, s < m ∧ ((s : ℚ) + β) / (m : ℚ) = c := by
      intro m k β hm hkm hβ
      have hcm : c * (m : ℚ) = (k : ℚ) * γ + ((k * s_e : ℕ) : ℚ) := by
        calc c * (m : ℚ) = (k : ℚ) * (c * (d : ℚ)) := by rw [← hkm]; ring
          _ = (k : ℚ) * γ + ((k * s_e : ℕ) : ℚ) := by rw [hcd]; push_cast; ring
      have hfr : Int.fract (c * (m : ℚ)) = β := by rw [hcm, Int.fract_add_natCast, hβ]
      have hfl_nn : 0 ≤ ⌊c * (m : ℚ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hc0 (Nat.cast_nonneg m))
      have hfl_lt : ⌊c * (m : ℚ)⌋ < (m : ℤ) :=
        Int.floor_lt.mpr (by have : (0 : ℚ) < m := Nat.cast_pos.mpr hm; push_cast; nlinarith)
      have hcast : ((⌊c * (m : ℚ)⌋.toNat : ℕ) : ℚ) = (⌊c * (m : ℚ)⌋ : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      refine ⟨⌊c * (m : ℚ)⌋.toNat, by omega, ?_⟩
      rw [hcast, ← hfr, Int.floor_add_fract, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    exact ⟨hstep hm_v ha_mulQ hγ.2.2.1, hstep hm_w hb_mulQ hγ.2.2.2⟩
  · rintro ⟨⟨s_v, _, hsv⟩, ⟨s_w, _, hsw⟩⟩
    have hfl_nn : 0 ≤ ⌊c * (d : ℚ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hc0 (Nat.cast_nonneg d))
    have hfl_lt : ⌊c * (d : ℚ)⌋ < (d : ℤ) :=
      Int.floor_lt.mpr (by have : (0 : ℚ) < d := Nat.cast_pos.mpr hd_pos; push_cast; nlinarith)
    let γ : ℚ := Int.fract (c * (d : ℚ)); let s_e : ℕ := ⌊c * (d : ℚ)⌋.toNat
    have hs_e_cast : (s_e : ℚ) = (⌊c * (d : ℚ)⌋ : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hγ_sum : γ + (s_e : ℚ) = c * (d : ℚ) := by rw [hs_e_cast, add_comm, Int.floor_add_fract]
    have hfrac : ∀ {m k s : ℕ} {β : ℚ}, 0 < m → 0 ≤ β → β < 1 → (k : ℚ) * (d : ℚ) = (m : ℚ) →
      ((s : ℚ) + β) / (m : ℚ) = c → β = Int.fract ((k : ℚ) * γ) := by
      intro m k s β hm hβ0 hβ1 hkm hs
      have hcm : c * (m : ℚ) = (s : ℚ) + β := by
        rw [← hs, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
      have hkg : (k : ℚ) * γ = β + (((s : ℤ) - (k : ℤ) * (s_e : ℤ) : ℤ) : ℚ) := by
        have h1 : (k : ℚ) * (γ + (s_e : ℚ)) = (s : ℚ) + β := by
          calc (k : ℚ) * (γ + (s_e : ℚ)) = c * ((k : ℚ) * (d : ℚ)) := by rw [hγ_sum]; ring
            _ = (s : ℚ) + β := by rw [hkm, hcm]
        push_cast; linarith
      rw [hkg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hβ0, hβ1⟩]
    refine ⟨γ, s_e, ⟨Int.fract_nonneg _, Int.fract_lt_one _,
        hfrac hm_v hβ_v0 hβ_v1 ha_mulQ hsv, hfrac hm_w hβ_w0 hβ_w1 hb_mulQ hsw⟩,
      by omega, by rw [hγ_sum, mul_div_cancel_right₀ _ hd0]⟩
section TopologicalSpectrum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Vertex spectral exponent `α_v^s = (s + β_v) / m_v` for `v : ι`, `s : ℕ`. -/
def vertexSpecExp (_ : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (v : ι) (s : ℕ) : ℚ := ((s : ℚ) + β v) / (F v : ℚ)
theorem vertexSpecExp_def (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (v : ι) (s : ℕ) :
    G.vertexSpecExp F β v s = ((s : ℚ) + β v) / (F v : ℚ) := rfl
/-- Vertex spectral coefficient `R_v^s(β) = ∑_{u ≠ v} (E_u · E_v) {-β_u + (m_u / m_v) (s + β_v)} +
(-(F, E_v)) {(s + β_v) / m_v}`. -/
def vertexSpecCoeff (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (v : ι) (s : ℕ) : ℚ :=
  (∑ u ∈ Finset.univ.erase v, (G.interMatrix u v : ℚ) *
        Int.fract (-β u + (F u : ℚ) / (F v : ℚ) * ((s : ℚ) + β v))) +
    ((-G.inter F (basisCycle v) : ℤ) : ℚ) * Int.fract (((s : ℚ) + β v) / (F v : ℚ))
theorem vertexSpecCoeff_def (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (v : ι) (s : ℕ) :
    G.vertexSpecCoeff F β v s = (∑ u ∈ Finset.univ.erase v, (G.interMatrix u v : ℚ) *
            Int.fract (-β u + (F u : ℚ) / (F v : ℚ) * ((s : ℚ) + β v))) +
        ((-G.inter F (basisCycle v) : ℤ) : ℚ) * Int.fract (((s : ℚ) + β v) / (F v : ℚ)) := rfl
/-- Rational-valued vertex contribution `TSp_{[0, 1), v}^β ∈ ℚ[ℚ]` at a vertex `v : ι`. -/
noncomputable def vertexSpecQ (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (v : ι) : AddMonoidAlgebra ℚ ℚ :=
  ∑ s ∈ Finset.range (F v).toNat, AddMonoidAlgebra.single (G.vertexSpecExp F β v s)
      (G.vertexSpecCoeff F β v s + (G.genus v : ℚ) - 1)
theorem vertexSpecQ_coeff (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) (v : ι)
    (c : ℚ) : (G.vertexSpecQ F β v).coeff c = ∑ s ∈ Finset.range (F v).toNat, if G.vertexSpecExp F
    β v s = c then G.vertexSpecCoeff F β v s + (G.genus v : ℚ) - 1 else 0 := by
  rw [vertexSpecQ, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun s _ ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
/-- Single-edge spectral contribution `∑_{s < gcd(m_u, m_v)} t^{(γ + s) / gcd(m_u, m_v)} ∈ ℚ[ℚ]` if
the edge congruence system for `(u, v)` admits a solution `γ ∈ [0, 1)`, and `0` otherwise. -/
noncomputable def edgeSpecTermQ (_ : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    (u v : ι) : AddMonoidAlgebra ℚ ℚ := by
  classical
  exact if h : ∃ γ : ℚ, IsEdgeSpecSol (F u).toNat (F v).toNat (β u) (β v) γ then
    ∑ s ∈ Finset.range (Nat.gcd (F u).toNat (F v).toNat), AddMonoidAlgebra.single
        ((h.choose + (s : ℚ)) / (Nat.gcd (F u).toNat (F v).toNat : ℚ)) (1 : ℚ)
  else 0
/-- Symmetry `G.edgeSpecTermQ F β u v = G.edgeSpecTermQ F β v u`. -/
theorem edgeSpecTermQ_symm (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) (u v : ι) :
    G.edgeSpecTermQ F β u v = G.edgeSpecTermQ F β v u := by
  classical
  simp only [edgeSpecTermQ]
  by_cases h : ∃ γ : ℚ, IsEdgeSpecSol (F u).toNat (F v).toNat (β u) (β v) γ
  · have h' : ∃ γ : ℚ, IsEdgeSpecSol (F v).toNat (F u).toNat (β v) (β u) γ :=
      let ⟨γ, hγ⟩ := h; ⟨γ, (isEdgeSpecSol_comm _ _ _ _ _).mp hγ⟩
    simp only [h, h', ↓reduceDIte]
    by_cases h0 : (F u).toNat = 0 ∧ (F v).toNat = 0; · simp [h0.1, h0.2]
    · have hch : h.choose = h'.choose :=
        edgeSpecSol_unique (by omega) h.choose_spec
          ((isEdgeSpecSol_comm _ _ _ _ _).mpr h'.choose_spec)
      rw [hch, Nat.gcd_comm]
  · have h' : ¬ ∃ γ : ℚ, IsEdgeSpecSol (F v).toNat (F u).toNat (β v) (β u) γ := fun ⟨γ, hγ⟩ ↦
      h ⟨γ, (isEdgeSpecSol_comm _ _ _ _ _).mpr hγ⟩
    simp only [h, h', ↓reduceDIte]
/-- Coefficient formula for `edgeSpecTermQ`: `1` iff `(γ, s)` exists solving the edge system with
`(γ + s) / gcd(m_u, m_v) = c`, and `0` otherwise. -/
theorem edgeSpecTermQ_coeff (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) (u v : ι)
    (c : ℚ) : (G.edgeSpecTermQ F β u v).coeff c = @ite ℚ
    (∃ γ : ℚ, ∃ s : ℕ, IsEdgeSpecSol (F u).toNat (F v).toNat (β u) (β v) γ ∧ s < Nat.gcd (F
      u).toNat (F v).toNat ∧ (γ + (s : ℚ)) / (Nat.gcd (F u).toNat (F v).toNat : ℚ) = c)
    (Classical.dec _) 1 0 := by
  classical
  simp only [edgeSpecTermQ]; split_ifs with h hex hex
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; obtain ⟨γ, s₀, hγ, hs₀, hc⟩ := hex
    have hd_pos : 0 < Nat.gcd (F u).toNat (F v).toNat := Nat.pos_of_ne_zero (by omega)
    have hm : 0 < (F u).toNat ∨ 0 < (F v).toNat := by
      by_contra h0; push Not at h0; have h1 : (F u).toNat = 0 := Nat.eq_zero_of_le_zero h0.1
      have h2 : (F v).toNat = 0 := Nat.eq_zero_of_le_zero h0.2; simp [h1, h2] at hd_pos
    have hch : h.choose = γ := edgeSpecSol_unique hm h.choose_spec hγ; rw [Finset.sum_eq_single s₀]
    · simp [AddMonoidAlgebra.coeff_single, hch, hc]
    · intro s _ hne
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]; intro heq
      exact absurd (edgeSpecSol_pair_unique hd_pos h.choose_spec.1 h.choose_spec.2.1
        hγ.1 hγ.2.1 (heq.trans hc.symm)).2 hne
    · intro hnot; exact absurd (Finset.mem_range.mpr hs₀) hnot
  · rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]; intro heq
    exact absurd ⟨h.choose, s, h.choose_spec, Finset.mem_range.mp hs, heq⟩ hex
  · obtain ⟨γ, _, hγ, _, _⟩ := hex; exact absurd ⟨γ, hγ⟩ h
  · simp
/-- Rational-valued half-open topological spectrum `TSp_{[0, 1)}^β ∈ ℚ[ℚ]`, combining all vertex
contributions `vertexSpecQ` and unordered edge contributions weighted by `G.interMatrix u v`. -/
noncomputable def topSpectrumIcoQ (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) :
    AddMonoidAlgebra ℚ ℚ :=
  (∑ v : ι, G.vertexSpecQ F β v) + (1 / 2 : ℚ) •
      ∑ u : ι, ∑ v ∈ Finset.univ.erase u, (G.interMatrix u v : ℚ) • G.edgeSpecTermQ F β u v
theorem topSpectrumIcoQ_coeff (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) (c : ℚ)
    : (G.topSpectrumIcoQ F β).coeff c = (∑ v : ι, (G.vertexSpecQ F β v).coeff c) + (1 / 2 : ℚ) * ∑
    u : ι, ∑ v ∈ Finset.univ.erase u, (G.interMatrix u v : ℚ) * (G.edgeSpecTermQ F β u v).coeff c
    := by
  rw [topSpectrumIcoQ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 2; rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
/-- When `0 < F v` and `β v ∈ [0, 1)` for all `v`, `topSpectrumIcoQ` is supported in `[0, 1)`. -/
theorem topSpectrumIcoQ_coeff_eq_zero_of_not_mem_Ico (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) {β : ι → ℚ}
    (hβ : ∀ v : ι, 0 ≤ β v ∧ β v < 1) {c : ℚ} (hc : c < 0 ∨ 1 ≤ c) :
    (G.topSpectrumIcoQ F β).coeff c = 0 := by
  classical
  rw [G.topSpectrumIcoQ_coeff]
  have hv0 : ∑ v : ι, (G.vertexSpecQ F β v).coeff c = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [G.vertexSpecQ_coeff]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [ite_eq_right_iff]; intro heq
    have hs_lt : (s : ℚ) + 1 ≤ (F v : ℚ) := by
      have h1 : s < (F v).toNat := Finset.mem_range.mp hs
      have h2 : ((F v).toNat : ℤ) = F v := Int.toNat_of_nonneg (hFpos v).le
      exact_mod_cast (by omega : (s : ℤ) + 1 ≤ F v)
    have hFv : (0 : ℚ) < (F v : ℚ) := Int.cast_pos.mpr (hFpos v)
    have h0 : 0 ≤ G.vertexSpecExp F β v s :=
      div_nonneg (add_nonneg (Nat.cast_nonneg s) (hβ v).1) hFv.le
    have h1 : G.vertexSpecExp F β v s < 1 := (div_lt_one hFv).mpr (by linarith [(hβ v).2])
    rcases hc with hlt | hge <;> linarith
  have he0 : ∑ u : ι, ∑ v ∈ Finset.univ.erase u,
      (G.interMatrix u v : ℚ) * (G.edgeSpecTermQ F β u v).coeff c = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [G.edgeSpecTermQ_coeff]
    have hzero : (if ∃ γ : ℚ, ∃ s : ℕ, IsEdgeSpecSol (F u).toNat (F v).toNat (β u) (β v) γ ∧
        s < Nat.gcd (F u).toNat (F v).toNat ∧
        (γ + (s : ℚ)) / (Nat.gcd (F u).toNat (F v).toNat : ℚ) = c then (1 : ℚ) else 0) = 0 := by
      rw [ite_eq_right_iff]; rintro ⟨γ, s, hγ, hs, heq⟩
      have hd_pos : 0 < Nat.gcd (F u).toNat (F v).toNat := Nat.pos_of_ne_zero (by omega)
      have hdQ : (0 : ℚ) < (Nat.gcd (F u).toNat (F v).toNat : ℚ) := Nat.cast_pos.mpr hd_pos
      have h0 : 0 ≤ (γ + (s : ℚ)) / (Nat.gcd (F u).toNat (F v).toNat : ℚ) :=
        div_nonneg (add_nonneg hγ.1 (Nat.cast_nonneg s)) hdQ.le
      have hs_le : (s : ℚ) + 1 ≤ (Nat.gcd (F u).toNat (F v).toNat : ℚ) := by exact_mod_cast hs
      have h1 : (γ + (s : ℚ)) / (Nat.gcd (F u).toNat (F v).toNat : ℚ) < 1 :=
        (div_lt_one hdQ).mpr (by linarith [hγ.2.1])
      rcases hc with hlt | hge <;> linarith
    rw [hzero, mul_zero]
  rw [hv0, he0, mul_zero, add_zero]
/-- Integral half-open topological spectrum `TSp_{[0, 1)}^β ∈ ℤ[ℚ]`, obtained by taking floors of
the coefficients of `topSpectrumIcoQ` (which are exact integers whenever `β = fractCycle (-Z)` for
`Z ∈ G.dualLattice`). -/
noncomputable def topSpectrumIco (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) :
    AddMonoidAlgebra ℤ ℚ :=
  AddMonoidAlgebra.ofCoeff ((G.topSpectrumIcoQ F β).coeff.mapRange Int.floor (by simp))
@[simp, grind =] theorem topSpectrumIco_coeff (G : ResolutionGraph ι) (F : ExceptionalCycle ι)
    (β : ι → ℚ) (c : ℚ) :
    (G.topSpectrumIco F β).coeff c = ⌊(G.topSpectrumIcoQ F β).coeff c⌋ := by simp [topSpectrumIco]
theorem topSpectrumIco_coeff_eq_zero_of_not_mem_Ico (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) {β : ι → ℚ}
    (hβ : ∀ v : ι, 0 ≤ β v ∧ β v < 1) {c : ℚ} (hc : c < 0 ∨ 1 ≤ c) :
    (G.topSpectrumIco F β).coeff c = 0 := by
  rw [G.topSpectrumIco_coeff, G.topSpectrumIcoQ_coeff_eq_zero_of_not_mem_Ico hFpos hβ hc,
    Int.floor_zero]
/-- Integral closed topological spectrum `TSp_{[0, 1]}^β ∈ ℤ[ℚ]`, extending `topSpectrumIco` with
the `t^1` contribution `τ(0) + ∑_{v : β v = 0} (-(F, E_v))`. -/
noncomputable def topSpectrumIcc (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ) :
    AddMonoidAlgebra ℤ ℚ :=
  G.topSpectrumIco F β + AddMonoidAlgebra.single 1
      ((G.topSpectrumIco F β).coeff 0 +
        ∑ v ∈ Finset.univ.filter (fun v ↦ β v = 0), (-G.inter F (basisCycle v)))
theorem topSpectrumIcc_coeff_of_ne_one (G : ResolutionGraph ι) (F : ExceptionalCycle ι) (β : ι → ℚ)
    {c : ℚ} (hc : c ≠ 1) : (G.topSpectrumIcc F β).coeff c = (G.topSpectrumIco F β).coeff c := by
  simp [topSpectrumIcc, hc.symm]
theorem topSpectrumIcc_coeff_one (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {β : ι → ℚ} (hβ : ∀ v : ι, 0 ≤ β v ∧ β v < 1) :
    (G.topSpectrumIcc F β).coeff 1 = (G.topSpectrumIco F β).coeff 0 +
        ∑ v ∈ Finset.univ.filter (fun v ↦ β v = 0), (-G.inter F (basisCycle v)) := by
  rw [topSpectrumIcc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    G.topSpectrumIco_coeff_eq_zero_of_not_mem_Ico hFpos hβ (Or.inr le_rfl)]; simp
theorem topSpectrumIcc_coeff_eq_zero_of_not_mem_Icc (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) {β : ι → ℚ}
    (hβ : ∀ v : ι, 0 ≤ β v ∧ β v < 1) {c : ℚ} (hc : c < 0 ∨ 1 < c) :
    (G.topSpectrumIcc F β).coeff c = 0 := by
  rw [G.topSpectrumIcc_coeff_of_ne_one F β (by rcases hc with h | h <;> linarith)]
  exact G.topSpectrumIco_coeff_eq_zero_of_not_mem_Ico hFpos hβ (hc.imp id le_of_lt)
private lemma fractCycle_eq_sub_floorCycle {ι : Type*} (x : ι → ℚ) :
    fractCycle x = x - ofCycle (floorCycle x) := by
  have h := ofCycle_floorCycle_add_fractCycle x
  ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
/-- On a connected resolution graph, every nonzero element of `lipmanCone` has strictly positive
coordinates at every vertex. -/
theorem apply_pos_of_mem_lipmanCone_of_isConnected (G : ResolutionGraph ι) (hG : G.IsConnected)
    {F : ExceptionalCycle ι} (hF : F ∈ G.lipmanCone) (hFne : F ≠ 0) (v : ι) : 0 < F v :=
  Int.cast_pos.mp <| G.apply_pos_of_mem_ratLipmanCone_of_isConnected hG
    ((G.ofCycle_mem_ratLipmanCone_iff).mpr hF)
    (fun h0 ↦ hFne (ofCycle_injective (h0.trans ofCycle_zero.symm))) v
/-- Characterization of the jumping support `D_c` for `c ∈ [0, 1)` in terms of vertex spectral
exponents `vertexSpecExp F (fractCycle (-Z)) v s = c`. -/
theorem mem_jumpSupport_iff_exists_vertexSpecExp (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) (Z : ι → ℚ) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) (v : ι) : v ∈
    jumpSupport (c : ℝ) (ofCycle F) Z ↔ ∃ s : ℕ, s < (F v).toNat ∧ G.vertexSpecExp F
    (fractCycle (-Z)) v s = c := by
  rw [mem_jumpSupport]; have hFv_pos : (0 : ℚ) < (F v : ℚ) := Int.cast_pos.mpr (hFpos v)
  have htoNat : ((F v).toNat : ℤ) = F v := Int.toNat_of_nonneg (hFpos v).le; constructor
  · rintro ⟨k, hk⟩
    have hq : c * (F v : ℚ) + Z v = (k : ℚ) := by
      refine Rat.cast_injective (α := ℝ) ?_; push_cast; simpa [ofCycle_apply] using hk
    set n : ℤ := k + ⌊-Z v⌋
    have hn_eq : (n : ℚ) = c * (F v : ℚ) - Int.fract (-Z v) := by
      simp only [n, Int.cast_add, Int.fract]; linarith
    have hfr0 : 0 ≤ Int.fract (-Z v) := Int.fract_nonneg _
    have hfr1 : Int.fract (-Z v) < 1 := Int.fract_lt_one _
    have hn_nn : 0 ≤ n := by
      have : (-1 : ℤ) < n := (Int.cast_lt (R := ℚ)).mp (by push_cast; nlinarith); omega
    have hn_ltZ : n < F v := (Int.cast_lt (R := ℚ)).mp (by nlinarith)
    have hncast : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn_nn
    refine ⟨n.toNat, by omega, ?_⟩
    rw [vertexSpecExp_def, fractCycle_apply, Pi.neg_apply, hncast, hn_eq, sub_add_cancel,
      mul_div_cancel_right₀ _ hFv_pos.ne']
  · rintro ⟨s, _, hs⟩
    rw [vertexSpecExp_def, fractCycle_apply, Pi.neg_apply] at hs
    have hmul : (s : ℚ) + Int.fract (-Z v) = c * (F v : ℚ) := by
      rw [← hs, div_mul_cancel₀ _ hFv_pos.ne']
    refine ⟨(s : ℤ) - ⌊-Z v⌋, ?_⟩
    have hq : c * (F v : ℚ) + Z v = (((s : ℤ) - ⌊-Z v⌋ : ℤ) : ℚ) := by
      simp only [Int.fract] at hmul; push_cast; linarith
    simpa [ofCycle_apply] using congrArg (Rat.cast : ℚ → ℝ) hq
/-- Evaluation of `R_v^s(fractCycle (-Z))` as the intersection pairing `(Δ_c, E_v) - c * (F, E_v)`
where `c = α_v^s` and `Δ_c = fractCycle (Z + c • ofCycle F)`. -/
theorem vertexSpecCoeff_eq_interQ (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) (Z : ι → ℚ) {v : ι} {s : ℕ} (hs : s < (F v).toNat) :
    let c := G.vertexSpecExp F (fractCycle (-Z)) v s
    G.vertexSpecCoeff F (fractCycle (-Z)) v s =
      G.interQ (fractCycle (Z + c • ofCycle F)) (ofCycle (basisCycle v)) -
        c * (G.inter F (basisCycle v) : ℚ) := by
  intro c; have hFv_pos : (0 : ℚ) < (F v : ℚ) := Int.cast_pos.mpr (hFpos v)
  have hFv_ne : (F v : ℚ) ≠ 0 := hFv_pos.ne'
  have hc_eq : ((s : ℚ) + fractCycle (-Z) v) / (F v : ℚ) = c := rfl
  have hc_mul : c * (F v : ℚ) = (s : ℚ) + Int.fract (-Z v) := by
    simp only [c, vertexSpecExp_def, fractCycle_apply, Pi.neg_apply]; exact div_mul_cancel₀ _ hFv_ne
  have hs_le : (s : ℚ) + 1 ≤ (F v : ℚ) := by
    have h2 : ((F v).toNat : ℤ) = F v := Int.toNat_of_nonneg (hFpos v).le
    exact_mod_cast (by omega : (s : ℤ) + 1 ≤ F v)
  have hc0 : 0 ≤ c := div_nonneg (add_nonneg (Nat.cast_nonneg s) (Int.fract_nonneg _)) hFv_pos.le
  have hc1 : c < 1 := by
    rw [← hc_eq, fractCycle_apply, Pi.neg_apply, div_lt_one hFv_pos]
    linarith [Int.fract_lt_one (-Z v)]
  have hdiag : fractCycle (Z + c • ofCycle F) v = 0 := by
    rw [fractCycle_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofCycle_apply, hc_mul]
    rw [show Z v + ((s : ℚ) + Int.fract (-Z v)) = (((s : ℤ) - ⌊-Z v⌋ : ℤ) : ℚ) by
      simp only [Int.fract]; push_cast; ring, Int.fract_intCast]
  have hterm : ∀ u : ι,
      Int.fract (-fractCycle (-Z) u + (F u : ℚ) / (F v : ℚ) * ((s : ℚ) + fractCycle (-Z) v)) =
        fractCycle (Z + c • ofCycle F) u := fun u ↦ by
    have harg : -fractCycle (-Z) u + (F u : ℚ) / (F v : ℚ) * ((s : ℚ) + fractCycle (-Z) v) =
        (Z + c • ofCycle F) u + (⌊-Z u⌋ : ℚ) := by
      simp only [fractCycle_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ofCycle_apply, Int.fract, c, vertexSpecExp_def]; field_simp [hFv_ne]; ring
    rw [harg, Int.fract_add_intCast, fractCycle_apply]
  rw [vertexSpecCoeff_def, G.interQ_basisCycle_right]
  have hsum : (∑ u ∈ Finset.univ.erase v, (G.interMatrix u v : ℚ) *
          Int.fract (-fractCycle (-Z) u + (F u : ℚ) / (F v : ℚ) * ((s : ℚ) + fractCycle (-Z) v))) =
      ∑ u : ι, fractCycle (Z + c • ofCycle F) u * (G.interMatrix u v : ℚ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdiag, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hterm u, mul_comm]
  rw [hsum, hc_eq, Int.fract_eq_self.mpr ⟨hc0, hc1⟩]; push_cast; ring
/-- Rewriting `vertexSpecCoeff` with the `c * (F, E_v)` term cancelled identically:
`R_v^s(fractCycle (-Z)) = (Z, E_v) - (⌊Z + c F⌋, E_v)`. -/
theorem vertexSpecCoeff_eq_interQ_sub_inter (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) (Z : ι → ℚ) {v : ι} {s : ℕ} (hs : s < (F v).toNat) :
    let c := G.vertexSpecExp F (fractCycle (-Z)) v s
    G.vertexSpecCoeff F (fractCycle (-Z)) v s = G.interQ Z (ofCycle (basisCycle v)) -
        (G.inter (floorCycle (Z + c • ofCycle F)) (basisCycle v) : ℚ) := by
  intro c
  rw [G.vertexSpecCoeff_eq_interQ hFpos Z hs, fractCycle_eq_sub_floorCycle, G.interQ_sub_left,
    G.interQ_add_left, G.interQ_smul_left, G.interQ_ofCycle, G.interQ_ofCycle]; ring
/-- Whenever `Z ∈ G.dualLattice`, every vertex spectral coefficient `R_v^s(fractCycle (-Z))` is an
exact integer. -/
theorem vertexSpecCoeff_isInt_of_mem_dualLattice (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {Z : ι → ℚ} (hZ : Z ∈ G.dualLattice) {v : ι} {s : ℕ}
    (hs : s < (F v).toNat) : ∃ k : ℤ, G.vertexSpecCoeff F (fractCycle (-Z)) v s = (k : ℚ) := by
  obtain ⟨m, hm⟩ := hZ v
  refine ⟨m - G.inter (floorCycle (Z + G.vertexSpecExp F (fractCycle (-Z)) v s • ofCycle F))
      (basisCycle v), ?_⟩
  rw [G.vertexSpecCoeff_eq_interQ_sub_inter hFpos Z hs, hm]; push_cast; rfl
/-- Combinatorial core of the jumping-multiplicity formula (over `ℚ`, for any `Z : ι → ℚ`): for `c
∈ [0, 1)`, the coefficient of `t^c` in `TSp_{[0, 1)}^{{-Z}}` equals `(Δ_c, D_c) - c * (F, D_c) -
χ(D_c)`. -/
theorem topSpectrumIcoQ_coeff_eq_jumpingFormula (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) (Z : ι → ℚ) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) Z)
    let Δ := fractCycle (Z + c • ofCycle F)
    (G.topSpectrumIcoQ F (fractCycle (-Z))).coeff c =
      G.interQ Δ (ofCycle D) - c * (G.inter F D : ℚ) - (G.cycleEuler D : ℚ) := by
  intro D Δ; set B : Finset ι := jumpSupport (c : ℝ) (ofCycle F) Z
  have hβ : ∀ v : ι, 0 ≤ fractCycle (-Z) v ∧ fractCycle (-Z) v < 1 :=
    fun v ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hmv_pos : ∀ v : ι, 0 < (F v).toNat := fun v ↦ by have := hFpos v; omega
  have htoNatQ : ∀ v : ι, ((F v).toNat : ℚ) = (F v : ℚ) := fun v ↦ by
    exact_mod_cast Int.toNat_of_nonneg (hFpos v).le
  have hverts : (∑ v : ι, (G.vertexSpecQ F (fractCycle (-Z)) v).coeff c) = G.interQ Δ (ofCycle D) -
    c * (G.inter F D : ℚ) + (∑ v ∈ B, (G.genus v : ℚ)) - (B.card : ℚ) := by
    have hv_each : ∀ v : ι, (G.vertexSpecQ F (fractCycle (-Z)) v).coeff c = if v ∈ B then
          G.interQ Δ (ofCycle (basisCycle v)) - c * (G.inter F (basisCycle v) : ℚ) +
            (G.genus v : ℚ) - 1
        else 0 := fun v ↦ by
      rw [G.vertexSpecQ_coeff]
      by_cases hv : v ∈ B
      · simp only [hv, ↓reduceIte]
        obtain ⟨s₀, hs₀, hsc⟩ :=
          (G.mem_jumpSupport_iff_exists_vertexSpecExp hFpos Z hc0 hc1 v).mp hv
        rw [Finset.sum_eq_single s₀]
        · simp only [hsc, ↓reduceIte]; have hcoeff := G.vertexSpecCoeff_eq_interQ hFpos Z hs₀
          dsimp only at hcoeff; rw [hsc] at hcoeff; rw [hcoeff]
        · intro s _ hne; rw [ite_eq_right_iff]; intro heq
          have heq' : ((s : ℚ) + fractCycle (-Z) v) / ((F v).toNat : ℚ) =
              ((s₀ : ℚ) + fractCycle (-Z) v) / ((F v).toNat : ℚ) := by
            simpa [vertexSpecExp_def, htoNatQ v] using heq.trans hsc.symm
          exact absurd (vertexSpec_nat_unique (hmv_pos v) heq') hne
        · intro hnot; exact absurd (Finset.mem_range.mpr hs₀) hnot
      · simp only [hv, ↓reduceIte]; refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [ite_eq_right_iff]; intro heq
        exact absurd ((G.mem_jumpSupport_iff_exists_vertexSpecExp hFpos Z hc0 hc1 v).mpr
          ⟨s, Finset.mem_range.mp hs, heq⟩) hv
    simp_rw [hv_each]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun v ↦ v ∈ B) = B by ext; simp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hΔD : G.interQ Δ (ofCycle D) = ∑ v ∈ B, G.interQ Δ (ofCycle (basisCycle v)) := by
      change G.interQ Δ (ofCycle (reducedCycle B)) = _
      rw [ofCycle_reducedCycle_eq_sum, G.interQ_sum_right]
    have hFD : (G.inter F D : ℚ) = ∑ v ∈ B, (G.inter F (basisCycle v) : ℚ) := by
      rw [← G.interQ_ofCycle F D, show D = reducedCycle B from rfl,
        ofCycle_reducedCycle_eq_sum, G.interQ_sum_right]
      exact Finset.sum_congr rfl fun v _ ↦ G.interQ_ofCycle F (basisCycle v)
    rw [hΔD, hFD]
  have hedges : (1 / 2 : ℚ) *
    (∑ u : ι, ∑ v ∈ Finset.univ.erase u, (G.interMatrix u v : ℚ) * (G.edgeSpecTermQ F (fractCycle
      (-Z)) u v).coeff c)
    = (G.edgeWeightSum B : ℚ) := by
    have he_each : ∀ u v : ι, (G.edgeSpecTermQ F (fractCycle (-Z)) u v).coeff c =
          if u ∈ B ∧ v ∈ B then 1 else 0 := fun u v ↦ by
      rw [G.edgeSpecTermQ_coeff]; refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [edgeSpecSol_iff_vertexSpec (hmv_pos u) (hmv_pos v) (hβ u).1 (hβ u).2 (hβ v).1 (hβ v).2
          hc0 hc1, G.mem_jumpSupport_iff_exists_vertexSpecExp hFpos Z hc0 hc1 u,
        G.mem_jumpSupport_iff_exists_vertexSpecExp hFpos Z hc0 hc1 v]
      simp only [vertexSpecExp_def, htoNatQ u, htoNatQ v]
    simp_rw [he_each]
    have h2 : (2 : ℚ) * (G.edgeWeightSum B : ℚ) = ∑ u : ι, ∑ v ∈ Finset.univ.erase u,
          (G.interMatrix u v : ℚ) * (if u ∈ B ∧ v ∈ B then 1 else 0) := by
      have h2Z := congrArg (Int.cast : ℤ → ℚ) (G.two_mul_edgeWeightSum B); push_cast at h2Z
      rw [h2Z, Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ B)
        (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu])]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_subset (Finset.erase_subset u B) fun v hv hnot ↦ by
        have : v = u := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hv⟩)
        simp [this]]
      rw [← Finset.sum_subset (Finset.erase_subset_erase u (Finset.subset_univ B))
        fun v hv hnot ↦ by
          have hvB : v ∉ B := fun h ↦ hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, h⟩)
          simp [hvB]]
      refine Finset.sum_congr rfl fun v hv ↦ by
        simp [(Finset.mem_erase.mp hv).1.symm, hu, (Finset.mem_erase.mp hv).2]
    linarith
  have heul := congrArg (Int.cast : ℤ → ℚ) (G.cycleEuler_reducedCycle B); push_cast at heul
  rw [G.topSpectrumIcoQ_coeff, hverts, hedges, show D = reducedCycle B from rfl, heul]; ring
/-- For any `Z ∈ G.dualLattice` and `∀ v, 0 < F v`, every coefficient of `topSpectrumIcoQ` is an
exact integer, so `topSpectrumIco` casts identically to `topSpectrumIcoQ`. -/
theorem topSpectrumIco_coeff_cast_eq_topSpectrumIcoQ (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) {Z : ι → ℚ} (hZ : Z ∈ G.dualLattice)
    (c : ℚ) : ((G.topSpectrumIco F (fractCycle (-Z))).coeff c : ℚ) =
    (G.topSpectrumIcoQ F (fractCycle (-Z))).coeff c := by
  have hβ : ∀ v : ι, 0 ≤ fractCycle (-Z) v ∧ fractCycle (-Z) v < 1 :=
    fun v ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  by_cases hc : 0 ≤ c ∧ c < 1
  · set B : Finset ι := jumpSupport (c : ℝ) (ofCycle F) Z
    set D : ExceptionalCycle ι := reducedCycle B
    have hq := G.topSpectrumIcoQ_coeff_eq_jumpingFormula hFpos Z hc.1 hc.2; dsimp only at hq
    have hm : G.interQ Z (ofCycle D) = ((∑ v ∈ B, (hZ v).choose : ℤ) : ℚ) := by
      change G.interQ Z (ofCycle (reducedCycle B)) = _
      rw [ofCycle_reducedCycle_eq_sum, G.interQ_sum_right, Int.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ (hZ v).choose_spec
    have hint : (G.topSpectrumIcoQ F (fractCycle (-Z))).coeff c =
        (((∑ v ∈ B, (hZ v).choose) - G.inter (floorCycle (Z + c • ofCycle F)) D -
          G.cycleEuler D : ℤ) : ℚ) := by
      rw [hq, fractCycle_eq_sub_floorCycle, G.interQ_sub_left, G.interQ_add_left,
        G.interQ_smul_left, G.interQ_ofCycle, G.interQ_ofCycle, hm]; push_cast; ring
    rw [G.topSpectrumIco_coeff, hint, Int.floor_intCast]
  · have hout : c < 0 ∨ 1 ≤ c := by
      by_cases h0 : c < 0; · exact Or.inl h0
      · exact Or.inr (not_lt.mp fun h1 ↦ hc ⟨not_lt.mp h0, h1⟩)
    rw [G.topSpectrumIco_coeff_eq_zero_of_not_mem_Ico hFpos hβ hout,
      G.topSpectrumIcoQ_coeff_eq_zero_of_not_mem_Ico hFpos hβ hout, Int.cast_zero]
/-- Integral half-open topological spectrum equals `(Δ_c, D_c) - c * (F, D_c) - χ(D_c)` for every
`Z ∈ G.dualLattice` and every `c ∈ [0, 1)`. -/
theorem topSpectrumIco_coeff_eq_jumpingFormula (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {Z : ι → ℚ} (hZ : Z ∈ G.dualLattice) {c : ℚ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) Z)
    let Δ := fractCycle (Z + c • ofCycle F)
    ((G.topSpectrumIco F (fractCycle (-Z))).coeff c : ℚ) =
      G.interQ Δ (ofCycle D) - c * (G.inter F D : ℚ) - (G.cycleEuler D : ℚ) := by
  rw [G.topSpectrumIco_coeff_cast_eq_topSpectrumIcoQ hFpos hZ c]
  exact G.topSpectrumIcoQ_coeff_eq_jumpingFormula hFpos Z hc0 hc1
/-- Combinatorial Euler-characteristic jump formula (for `Z = G.canonicalCycle` and any `c : ℚ`):
`χ(⌊Z_K + c F⌋) - χ(⌊Z_K + c F⌋ - D_c) = (Δ_c, D_c) - c (F, D_c) - χ(D_c)`. -/
theorem cycleEuler_sub_reducedCycle_eq_jumpingFormula (G : ResolutionGraph ι)
    (F : ExceptionalCycle ι) (c : ℚ) :
    let A := floorCycle (G.canonicalCycle + c • ofCycle F)
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) G.canonicalCycle)
    let Δ := fractCycle (G.canonicalCycle + c • ofCycle F)
    ((G.cycleEuler A - G.cycleEuler (A - D) : ℤ) : ℚ) =
      G.interQ Δ (ofCycle D) - c * (G.inter F D : ℚ) - (G.cycleEuler D : ℚ) := by
  intro A D Δ; have hsub := congrArg (Int.cast : ℤ → ℚ) (G.cycleEuler_sub A D); push_cast at hsub
  rw [show Δ = G.canonicalCycle + c • ofCycle F - ofCycle A from fractCycle_eq_sub_floorCycle _,
    G.interQ_sub_left, G.interQ_add_left, G.interQ_smul_left,
    G.interQ_canonicalCycle_ofCycle, G.interQ_ofCycle, G.interQ_ofCycle]
  push_cast; linarith
/-- Pure-`ℤ` identification of `TSp_{[0, 1)}^{{-Z_K}}` with the Euler-characteristic jump `χ(⌊Z_K +
c F⌋) - χ(⌊Z_K + c F⌋ - D_c)` for every `c ∈ [0, 1)`. -/
theorem topSpectrumIco_coeff_eq_cycleEuler_sub (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let A := floorCycle (G.canonicalCycle + c • ofCycle F)
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) G.canonicalCycle)
    (G.topSpectrumIco F (fractCycle (-G.canonicalCycle))).coeff c =
      G.cycleEuler A - G.cycleEuler (A - D) := by
  intro A D; apply Int.cast_injective (α := ℚ)
  rw [G.topSpectrumIco_coeff_eq_jumpingFormula hFpos G.canonicalCycle_mem_dualLattice hc0 hc1,
    G.cycleEuler_sub_reducedCycle_eq_jumpingFormula F c]
/-- Integral closed topological spectrum `TSp_{[0, 1]}^{{-Z}}` satisfies the jumping formula `(Δ_c,
D_c) - c (F, D_c) - χ(D_c)` for every `Z ∈ G.dualLattice` and every `c ∈ [0, 1]`. -/
theorem topSpectrumIcc_coeff_eq_jumpingFormula (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {Z : ι → ℚ} (hZ : Z ∈ G.dualLattice) {c : ℚ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) Z)
    let Δ := fractCycle (Z + c • ofCycle F)
    ((G.topSpectrumIcc F (fractCycle (-Z))).coeff c : ℚ) =
      G.interQ Δ (ofCycle D) - c * (G.inter F D : ℚ) - (G.cycleEuler D : ℚ) := by
  intro D Δ
  have hβ : ∀ v : ι, 0 ≤ fractCycle (-Z) v ∧ fractCycle (-Z) v < 1 :=
    fun v ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rcases hc1.lt_or_eq with hlt | rfl
  · rw [G.topSpectrumIcc_coeff_of_ne_one F (fractCycle (-Z)) hlt.ne]
    exact G.topSpectrumIco_coeff_eq_jumpingFormula hFpos hZ hc0 hlt
  · rw [G.topSpectrumIcc_coeff_one hFpos hβ]
    have h0 := G.topSpectrumIco_coeff_eq_jumpingFormula hFpos hZ le_rfl zero_lt_one
    dsimp only at h0
    have hsupp1 : jumpSupport ((1 : ℚ) : ℝ) (ofCycle F) Z =
        jumpSupport ((0 : ℚ) : ℝ) (ofCycle F) Z := by
      simpa using jumpSupport_add_one (0 : ℝ) (isIntegralCycle_ofCycle F) Z
    have hfilt : Finset.univ.filter (fun v : ι ↦ fractCycle (-Z) v = 0) =
        jumpSupport ((0 : ℚ) : ℝ) (ofCycle F) Z := by
      ext v; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, mem_jumpSupport, fractCycle_apply,
        Pi.neg_apply, Rat.cast_zero, zero_mul, zero_add]
      refine ⟨fun hv ↦ ⟨-⌊-Z v⌋, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      · simp only [Int.fract] at hv
        exact_mod_cast (by push_cast; linarith : Z v = ((-⌊-Z v⌋ : ℤ) : ℚ))
      · rw [Rat.cast_injective (by simpa using hk : ((Z v : ℚ) : ℝ) = ((k : ℚ) : ℝ)),
          ← Int.cast_neg, Int.fract_intCast]
    have hΔ1 : Δ = fractCycle (Z + (0 : ℚ) • ofCycle F) := by
      simp only [Δ, one_smul, zero_smul, add_zero]; exact fractCycle_add_ofCycle Z F
    have hD1 : D = reducedCycle (jumpSupport ((0 : ℚ) : ℝ) (ofCycle F) Z) := by
      simp only [D, hsupp1]
    have hFsum : ((∑ v ∈ Finset.univ.filter (fun v : ι ↦ fractCycle (-Z) v = 0),
          (-G.inter F (basisCycle v)) : ℤ) : ℚ) = -(G.inter F D : ℚ) := by
      rw [hfilt, hD1, ← G.interQ_ofCycle F (reducedCycle _), ofCycle_reducedCycle_eq_sum,
        G.interQ_sum_right, Int.cast_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [G.interQ_ofCycle, Int.cast_neg]
    rw [Int.cast_add, h0, hFsum, hΔ1, hD1]; ring
/-- Pure-`ℤ` identification of `TSp_{[0, 1]}^{{-Z_K}}` with the Euler-characteristic jump `χ(⌊Z_K +
c F⌋) - χ(⌊Z_K + c F⌋ - D_c)` for every `c ∈ [0, 1]`. -/
theorem topSpectrumIcc_coeff_eq_cycleEuler_sub (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let A := floorCycle (G.canonicalCycle + c • ofCycle F)
    let D := reducedCycle (jumpSupport (c : ℝ) (ofCycle F) G.canonicalCycle)
    (G.topSpectrumIcc F (fractCycle (-G.canonicalCycle))).coeff c =
      G.cycleEuler A - G.cycleEuler (A - D) := by
  intro A D; apply Int.cast_injective (α := ℚ)
  rw [G.topSpectrumIcc_coeff_eq_jumpingFormula hFpos G.canonicalCycle_mem_dualLattice hc0 hc1,
    G.cycleEuler_sub_reducedCycle_eq_jumpingFormula F c]
/-- Constant term of `TSp_{[0, 1]}^{β = 0}`: `-χ(E) = ∑ g_v + |E| - |V|`. -/
theorem topSpectrumIcc_zero_coeff_zero (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) :
    (G.topSpectrumIcc F 0).coeff 0 = -G.cycleEuler (reducedCycle Finset.univ) := by
  have h := G.topSpectrumIcc_coeff_eq_jumpingFormula hFpos G.dualLattice.zero_mem
    (c := 0) le_rfl zero_le_one
  dsimp only at h
  rw [show fractCycle (-(0 : ι → ℚ)) = 0 by ext v; simp,
    show jumpSupport ((0 : ℚ) : ℝ) (ofCycle F) 0 = Finset.univ by
      ext v; simp only [mem_jumpSupport, Finset.mem_univ, iff_true, Rat.cast_zero, zero_mul,
        Pi.zero_apply, add_zero]; exact ⟨0, by simp⟩,
    show fractCycle ((0 : ι → ℚ) + (0 : ℚ) • ofCycle F) = 0 by ext v; simp, G.interQ_zero_left] at h
  apply Int.cast_injective (α := ℚ); push_cast; linarith
/-- `t^1` coefficient of `TSp_{[0, 1]}^{β = 0}`: `-χ(E) - (F, E) = #A + ∑ g_v + |E| - |V|`. -/
theorem topSpectrumIcc_zero_coeff_one (G : ResolutionGraph ι) {F : ExceptionalCycle ι}
    (hFpos : ∀ v : ι, 0 < F v) : (G.topSpectrumIcc F 0).coeff 1 = -G.cycleEuler
    (reducedCycle Finset.univ) - G.inter F (reducedCycle Finset.univ) := by
  have h := G.topSpectrumIcc_coeff_eq_jumpingFormula hFpos G.dualLattice.zero_mem
    (c := 1) zero_le_one le_rfl
  dsimp only at h
  rw [show fractCycle (-(0 : ι → ℚ)) = 0 by ext v; simp,
    show jumpSupport ((1 : ℚ) : ℝ) (ofCycle F) 0 = Finset.univ by
      ext v; simp only [mem_jumpSupport, Finset.mem_univ, iff_true, Rat.cast_one, one_mul,
        Pi.zero_apply, Rat.cast_zero, add_zero, ofCycle_apply]; exact ⟨F v, by simp⟩,
    show fractCycle ((0 : ι → ℚ) + (1 : ℚ) • ofCycle F) = 0 by ext v; simp [ofCycle_apply],
    G.interQ_zero_left] at h
  apply Int.cast_injective (α := ℚ); push_cast; linarith
/-- Inclusion–exclusion Möbius transform on `ExceptionalCycle ι`: `mobiusCoeff h l = - ∑_{I ⊆ ι}
(-1)^|I| h(l + E_I)`. -/
def mobiusCoeff (h : ExceptionalCycle ι → ℤ) (l : ExceptionalCycle ι) : ℤ :=
  -∑ I : Finset ι, (-1 : ℤ) ^ I.card * h (l + reducedCycle I)
theorem mobiusCoeff_def (h : ExceptionalCycle ι → ℤ) (l : ExceptionalCycle ι) :
    mobiusCoeff h l = -∑ I : Finset ι, (-1 : ℤ) ^ I.card * h (l + reducedCycle I) := rfl
private lemma alternating_sum_eq_zero_of_pairing {α : Type*} [Fintype α] [DecidableEq α]
    (j : α) (f : Finset α → ℤ) (hf : ∀ I : Finset α, j ∉ I → f (insert j I) = f I) :
    ∑ I : Finset α, (-1 : ℤ) ^ I.card * f I = 0 := by
  let S₀ : Finset (Finset α) := Finset.univ.filter (fun I ↦ j ∉ I)
  let S₁ : Finset (Finset α) := Finset.univ.filter (fun I ↦ j ∈ I)
  have hdisj : Disjoint S₀ S₁ :=
    Finset.disjoint_left.mpr fun I h0 h1 ↦ (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hunion : S₀ ∪ S₁ = Finset.univ := by ext I; simp [S₀, S₁, em']
  rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ I ∈ S₁, (-1 : ℤ) ^ I.card * f I =
      ∑ I ∈ S₀, (-1 : ℤ) ^ (insert j I).card * f (insert j I) :=
    Finset.sum_bij (fun I _ ↦ I.erase j) (fun _ _ ↦ by simp [S₀])
      (fun I₁ h₁ I₂ h₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
      (fun I h0 ↦ ⟨insert j I, by simp [S₁], Finset.erase_insert (Finset.mem_filter.mp h0).2⟩)
      (fun I h1 ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp h1).2])
  rw [hbij, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun I h0 ↦ ?_
  have hj : j ∉ I := (Finset.mem_filter.mp h0).2
  rw [Finset.card_insert_of_notMem hj, hf I hj, pow_succ]; ring
/-- If `h` factors through the Artin–Laufer Lipman closure `G.lipmanClosure`, then `mobiusCoeff h`
is supported inside the Lipman cone `G.lipmanCone`. -/
theorem mobiusCoeff_eq_zero_of_not_mem_lipmanCone (G : ResolutionGraph ι)
    {h : ExceptionalCycle ι → ℤ} (hinv : ∀ l : ExceptionalCycle ι, h l = h (G.lipmanClosure l))
    {l : ExceptionalCycle ι} (hl : l ∉ G.lipmanCone) : mobiusCoeff h l = 0 := by
  rw [mem_lipmanCone] at hl; push Not at hl; obtain ⟨j, hj_pos⟩ := hl
  rw [mobiusCoeff_def, neg_eq_zero]
  refine alternating_sum_eq_zero_of_pairing j (fun I ↦ h (l + reducedCycle I)) fun I hj ↦ ?_
  rw [hinv (l + reducedCycle (insert j I)), hinv (l + reducedCycle I)]; congr 1
  refine le_antisymm ?_ (G.lipmanClosure_mono fun i ↦ by
    simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_insert]
    by_cases hi : i ∈ I; · simp [hi]
    · by_cases hij : i = j <;> simp [hi, hij, hj])
  refine G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone _) fun i ↦ ?_
  have hle := G.le_lipmanClosure (l + reducedCycle I)
  by_cases hij : i = j
  · subst hij
    have hlt : (l + reducedCycle I) i < G.lipmanClosure (l + reducedCycle I) i := by
      refine lt_of_le_of_ne (hle i) fun heq ↦ ?_
      have h1 : G.inter l (basisCycle i) ≤ G.inter (l + reducedCycle I) (basisCycle i) :=
        G.inter_basisCycle_right_mono_of_eq
          (fun k ↦ by have hk := reducedCycle_nonneg I k; simp only [Pi.zero_apply] at hk
                      simp only [Pi.add_apply]; omega) (by simp [hj])
      linarith [G.inter_basisCycle_right_mono_of_eq hle heq,
        G.lipmanClosure_mem_lipmanCone (l + reducedCycle I) i]
    simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_insert_self, ↓reduceIte, hj] at hlt ⊢
    omega
  · simpa [hij] using hle i
/-- On a connected resolution graph, coordinates of any cycle in `G.lipmanCone` are bounded by a
uniform positive integer multiple of any other coordinate. -/
theorem exists_coord_ratio_bound_of_isConnected (G : ResolutionGraph ι) (hG : G.IsConnected) :
    ∃ C : ℕ, 0 < C ∧ ∀ s ∈ G.lipmanCone, ∀ i j : ι, s i ≤ (C : ℤ) * s j := by
  have : Nonempty ι := hG.nonempty
  let ratio : ι × ι × ι → ℚ := fun p ↦ G.dualBasis p.1 p.2.1 / G.dualBasis p.1 p.2.2
  let M : ℚ := Finset.univ.sup' Finset.univ_nonempty ratio
  have hM_pos : 0 < M := by
    obtain ⟨i₀⟩ := hG.nonempty; exact lt_of_lt_of_le
      (div_pos (G.dualBasis_pos_of_isConnected hG i₀ i₀) (G.dualBasis_pos_of_isConnected hG i₀ i₀))
      (Finset.le_sup' ratio (Finset.mem_univ (i₀, i₀, i₀)))
  let C : ℕ := max 1 ⌈M⌉.toNat
  refine ⟨C, Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs i j ↦ ?_⟩
  have hMC : M ≤ (C : ℚ) := (Int.le_ceil M).trans (by
    have hto : (⌈M⌉.toNat : ℤ) = ⌈M⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hM_pos.le)
    have hle : ⌈M⌉.toNat ≤ C := le_max_right _ _; exact_mod_cast (by omega : ⌈M⌉ ≤ (C : ℤ)))
  have hq : (s i : ℚ) ≤ (C : ℚ) * (s j : ℚ) := by
    have hexp := G.eq_sum_neg_interQ_basisCycle_smul_dualBasis (ofCycle s)
    have hsc : ∀ r : ι, (s r : ℚ) = ∑ k : ι,
        (-G.interQ (ofCycle s) (ofCycle (basisCycle k))) * G.dualBasis k r := fun r ↦ by
      simpa [Finset.sum_apply, ofCycle_apply, Pi.smul_apply, smul_eq_mul] using congrFun hexp r
    rw [hsc i, hsc j, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc_nn : 0 ≤ -G.interQ (ofCycle s) (ofCycle (basisCycle k)) := by
      rw [G.interQ_ofCycle, neg_nonneg]; exact_mod_cast hs k
    have hrat : G.dualBasis k i ≤ (C : ℚ) * G.dualBasis k j :=
      (div_le_iff₀ (G.dualBasis_pos_of_isConnected hG k j)).mp
        ((Finset.le_sup' ratio (Finset.mem_univ (k, i, j))).trans hMC)
    calc (-G.interQ (ofCycle s) (ofCycle (basisCycle k))) * G.dualBasis k i
        ≤ (-G.interQ (ofCycle s) (ofCycle (basisCycle k))) * ((C : ℚ) * G.dualBasis k j) :=
          mul_le_mul_of_nonneg_left hrat hc_nn
      _ = (C : ℚ) * ((-G.interQ (ofCycle s) (ofCycle (basisCycle k))) * G.dualBasis k j) := by ring
  exact_mod_cast hq
/-- On a connected resolution graph, the set `{l ∈ G.lipmanCone | ¬(b ≤ l)}` is finite for every `b
: ExceptionalCycle ι`. -/
theorem finite_lipmanCone_not_ge (G : ResolutionGraph ι) (hG : G.IsConnected)
    (b : ExceptionalCycle ι) : {l ∈ G.lipmanCone | ¬(b ≤ l)}.Finite := by
  obtain ⟨C, _, hC⟩ := G.exists_coord_ratio_bound_of_isConnected hG
  let Bmax : ℤ := ∑ j : ι, ((b j).toNat : ℤ)
  have hsub : {l ∈ G.lipmanCone | ¬(b ≤ l)} ⊆
      (Fintype.piFinset (fun _ : ι ↦ Finset.Icc (0 : ℤ) ((C : ℤ) * Bmax)) :
        Set (ExceptionalCycle ι)) := by
    intro l ⟨hlS, hnot⟩; rw [Finset.mem_coe, Fintype.mem_piFinset]
    have hl_nn : 0 ≤ l := (G.mem_lipmanCone_iff_isAntiNef.mp hlS).nonneg
    have hnot' : ∃ j : ι, l j < b j := by by_contra hall; push Not at hall; exact hnot hall
    obtain ⟨j, hj⟩ := hnot'
    have hlj : l j ≤ Bmax := by
      have h1 : b j ≤ ((b j).toNat : ℤ) := by omega
      have h2 : ((b j).toNat : ℤ) ≤ Bmax :=
        Finset.single_le_sum (f := fun k ↦ ((b k).toNat : ℤ))
          (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
      omega
    exact fun i ↦ Finset.mem_Icc.mpr
      ⟨hl_nn i, (hC l hlS i j).trans (mul_le_mul_of_nonneg_left hlj (Int.natCast_nonneg C))⟩
  exact (Finset.finite_toSet _).subset hsub
/-- The finite set of Lipman-cone cycles `l ∈ G.lipmanCone` not above `b` (`¬(b ≤ l)`). -/
noncomputable def lipmanConeNotGe (G : ResolutionGraph ι) (hG : G.IsConnected)
    (b : ExceptionalCycle ι) : Finset (ExceptionalCycle ι) :=
  (G.finite_lipmanCone_not_ge hG b).toFinset
@[simp, grind =] theorem mem_lipmanConeNotGe (G : ResolutionGraph ι) (hG : G.IsConnected)
    (b l : ExceptionalCycle ι) :
    l ∈ G.lipmanConeNotGe hG b ↔ l ∈ G.lipmanCone ∧ ¬(b ≤ l) := Set.Finite.mem_toFinset _
/-- The finite set of Lipman-cone cycles `l ∈ G.lipmanCone` satisfying `a ≤ l` and `¬(b ≤ l)`. -/
noncomputable def lipmanConeInterval (G : ResolutionGraph ι) (hG : G.IsConnected)
    (a b : ExceptionalCycle ι) : Finset (ExceptionalCycle ι) :=
  (G.lipmanConeNotGe hG b).filter (fun l ↦ a ≤ l)
@[simp, grind =] theorem mem_lipmanConeInterval (G : ResolutionGraph ι) (hG : G.IsConnected)
    (a b l : ExceptionalCycle ι) :
    l ∈ G.lipmanConeInterval hG a b ↔ l ∈ G.lipmanCone ∧ a ≤ l ∧ ¬(b ≤ l) := by
  simp only [lipmanConeInterval, Finset.mem_filter, mem_lipmanConeNotGe]; tauto
private lemma lipmanConeInterval_eq_sdiff (G : ResolutionGraph ι) (hG : G.IsConnected)
    {a b : ExceptionalCycle ι} (hab : a ≤ b) : G.lipmanConeNotGe hG a ⊆ G.lipmanConeNotGe hG b ∧
    G.lipmanConeInterval hG a b = G.lipmanConeNotGe hG b \ G.lipmanConeNotGe hG a := by
  refine ⟨fun l hl ↦ ?_, by ext l; simp only [mem_lipmanConeInterval, Finset.mem_sdiff,
      mem_lipmanConeNotGe]; tauto⟩
  obtain ⟨hlS, hnot⟩ := (G.mem_lipmanConeNotGe hG a l).mp hl
  exact (G.mem_lipmanConeNotGe hG b l).mpr ⟨hlS, fun hbl ↦ hnot (hab.trans hbl)⟩
private lemma sum_Ico_sub_succ {f : ℤ → ℤ} {a b : ℤ} (hab : a ≤ b) :
    ∑ x ∈ Finset.Ico a b, (f x - f (x + 1)) = f a - f b := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ↑(k + 1)) = insert (a + ↑k) (Finset.Ico a (a + ↑k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega),
      show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 by push_cast; ring]; ring
private lemma powerset_insert_sum {α : Type*} [DecidableEq α] {k : α} {S : Finset α} (hk : k ∉ S)
    (g : Finset α → ℤ) : ∑ I ∈ (insert k S).powerset, g I = (∑ I ∈ S.powerset, g I) + ∑ I ∈
    S.powerset, g (insert k I) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]; intro I₁ h₁ I₂ h₂ heq
    have hk1 : k ∉ I₁ := fun h ↦ hk (Finset.mem_powerset.mp h₁ h)
    have hk2 : k ∉ I₂ := fun h ↦ hk (Finset.mem_powerset.mp h₂ h)
    simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using congrArg (fun T ↦ T.erase k) heq
  · refine Finset.disjoint_left.mpr fun I hIS hIimg ↦ ?_
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIimg
    exact hk (Finset.mem_powerset.mp hIS (Finset.mem_insert_self k J))
/-- Box-telescoping identity for `mobiusCoeff`: for any `h : ExceptionalCycle ι → ℤ` and `a ≤ b`,
summing `mobiusCoeff h` over the integer box `∏ i, [a i, b i)` equals `- ∑_{J ⊆ ι} (-1)^|J| h(fun i
↦ if i ∈ J then b i else a i)`. -/
theorem sum_box_mobiusCoeff (h : ExceptionalCycle ι → ℤ) {a b : ExceptionalCycle ι} (hab : a ≤ b) :
    ∑ l ∈ Fintype.piFinset (fun i : ι ↦ Finset.Ico (a i) (b i)), mobiusCoeff h l =
      -∑ J : Finset ι, (-1 : ℤ) ^ J.card * h (fun i ↦ if i ∈ J then b i else a i) := by
  have hgen : ∀ (S : Finset ι) (x₀ : ExceptionalCycle ι), ∑ l ∈ Fintype.piFinset
    (fun i : ι ↦ if i ∈ S then Finset.Ico (a i) (b i) else {x₀ i}), ∑ I ∈ S.powerset, (-1 : ℤ) ^
    I.card * h (l + reducedCycle I) = ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card * h
    (fun i ↦ if i ∈ S then (if i ∈ J then b i else a i) else x₀ i) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro x₀
      have hpi : Fintype.piFinset (fun i : ι ↦
            if i ∈ (∅ : Finset ι) then Finset.Ico (a i) (b i) else {x₀ i}) = {x₀} := by
        ext l; simp [funext_iff]
      rw [hpi]; simp
    | @insert k S hk ih =>
      intro x₀
      let boxS : ℤ → Finset (ExceptionalCycle ι) := fun t ↦
        Fintype.piFinset (fun i : ι ↦
          if i ∈ S then Finset.Ico (a i) (b i) else {Function.update x₀ k t i})
      let boxIns : Finset (ExceptionalCycle ι) :=
        Fintype.piFinset (fun i : ι ↦ if i ∈ insert k S then Finset.Ico (a i) (b i) else {x₀ i})
      have hpart : boxIns = (Finset.Ico (a k) (b k)).biUnion boxS := by
        ext l; simp only [boxIns, boxS, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_insert]
        refine ⟨fun hl ↦ ⟨l k, by simpa [hk] using hl k, fun i ↦ ?_⟩, fun ⟨t, ht, hl⟩ i ↦ ?_⟩
        · by_cases hiS : i ∈ S
          · simpa [hiS] using hl i
          · by_cases hik : i = k
            · subst hik; simp [hiS]
            · simpa [hiS, hik] using hl i
        · by_cases hiS : i ∈ S
          · simpa [hiS] using hl i
          · by_cases hik : i = k
            · subst hik; have hlk : l i = t := by simpa [hiS] using hl i
              simp [hiS, hlk, ht]
            · simpa [hiS, hik] using hl i
      have hdisj : Set.PairwiseDisjoint (Finset.Ico (a k) (b k) : Set ℤ) boxS := by
        intro t₁ _ t₂ _ hne; refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne ?_
        exact (by simpa [hk] using (Fintype.mem_piFinset.mp hl₁) k : l k = t₁).symm.trans
          (by simpa [hk] using (Fintype.mem_piFinset.mp hl₂) k)
      have hpow : ∀ l : ExceptionalCycle ι,
          ∑ I ∈ (insert k S).powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I) =
            (∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I)) - ∑ I ∈ S.powerset,
                (-1 : ℤ) ^ I.card * h (l + basisCycle k + reducedCycle I) := fun l ↦ by
        rw [powerset_insert_sum hk, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hkI : k ∉ I := fun h ↦ hk (Finset.mem_powerset.mp hI h)
        rw [Finset.card_insert_of_notMem hkI, reducedCycle_insert hkI, pow_succ,
          show l + (reducedCycle I + basisCycle k) = l + basisCycle k + reducedCycle I by abel]
        ring
      have hshift_mem : ∀ {t s : ℤ} {l : ExceptionalCycle ι}, l ∈ boxS t →
          l + s • basisCycle k ∈ boxS (t + s) := fun {t s l} hl ↦
        Fintype.mem_piFinset.mpr fun i ↦ by
          have hli := Fintype.mem_piFinset.mp hl i
          by_cases hiS : i ∈ S
          · have hik : i ≠ k := fun h ↦ hk (h ▸ hiS); simpa [hiS, hik] using hli
          · by_cases hik : i = k
            · subst hik; have hlk : l i = t := by simpa [hiS] using hli
              simp [hiS, hlk]
            · simpa [hiS, hik] using hli
      have hshift : ∀ t : ℤ, ∑ l ∈ boxS t,
              ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + basisCycle k + reducedCycle I) =
          ∑ l ∈ boxS (t + 1),
              ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I) := fun t ↦
        Finset.sum_bij (fun l _ ↦ l + basisCycle k)
          (fun _ hl ↦ by simpa using hshift_mem (s := 1) hl) (fun _ _ _ _ ↦ add_right_cancel)
          (fun l hl ↦ ⟨l - basisCycle k, by simpa [sub_eq_add_neg] using hshift_mem (s := -1) hl,
            sub_add_cancel l (basisCycle k)⟩) (fun _ _ ↦ rfl)
      have htele : ∑ l ∈ boxIns, ∑ I ∈ (insert k S).powerset,
            (-1 : ℤ) ^ I.card * h (l + reducedCycle I) =
          (∑ l ∈ boxS (a k), ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I)) -
            ∑ l ∈ boxS (b k), ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I) := by
        rw [hpart, Finset.sum_biUnion hdisj]; refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
          (sum_Ico_sub_succ (f := fun t ↦
            ∑ l ∈ boxS t, ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h (l + reducedCycle I)) (hab k))
        simp_rw [hpow, Finset.sum_sub_distrib, hshift t]
      change ∑ l ∈ boxIns, _ = _
      rw [htele, ih (Function.update x₀ k (a k)), ih (Function.update x₀ k (b k)),
        powerset_insert_sum hk, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hkJ : k ∉ J := fun h ↦ hk (Finset.mem_powerset.mp hJ h)
        congr 2; ext i; by_cases hiS : i ∈ S
        · simp [hiS]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hkJ : k ∉ J := fun h ↦ hk (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem hkJ, pow_succ]
        have hfun : (fun i : ι ↦
              if i ∈ insert k S then if i ∈ insert k J then b i else a i else x₀ i) =
            (fun i : ι ↦
              if i ∈ S then if i ∈ J then b i else a i else Function.update x₀ k (b k) i) := by
          ext i; by_cases hiS : i ∈ S
          · have hik : i ≠ k := fun h ↦ hk (h ▸ hiS); simp [hiS, hik]
          · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
        rw [hfun]; ring
  have hfull := hgen Finset.univ 0
  simp only [Finset.mem_univ, ↓reduceIte, Finset.powerset_univ] at hfull
  simp only [mobiusCoeff_def, Finset.sum_neg_distrib, hfull]
/-- Lipman-cone Möbius inversion: on a connected resolution graph, if `h` factors through
`G.lipmanClosure`, then summing `mobiusCoeff h` over `G.lipmanConeNotGe hG b` recovers `h b - h 0`.
-/
theorem sum_lipmanConeNotGe_mobiusCoeff (G : ResolutionGraph ι) (hG : G.IsConnected)
    {h : ExceptionalCycle ι → ℤ} (hinv : ∀ l : ExceptionalCycle ι, h l = h (G.lipmanClosure l))
    (b : ExceptionalCycle ι) : ∑ l ∈ G.lipmanConeNotGe hG b, mobiusCoeff h l = h b - h 0 := by
  let b' : ExceptionalCycle ι := b ⊔ 0; have hb'_nn : 0 ≤ b' := le_sup_right
  have hS_eq : G.lipmanConeNotGe hG b = G.lipmanConeNotGe hG b' := by
    ext l; simp only [mem_lipmanConeNotGe]; refine and_congr_right fun hl ↦ not_congr ?_
    have hl_nn : 0 ≤ l := (G.mem_lipmanCone_iff_isAntiNef.mp hl).nonneg
    exact ⟨fun hbl ↦ sup_le hbl hl_nn, fun hb'l ↦ le_sup_left.trans hb'l⟩
  rw [hS_eq, show h b = h b' by rw [hinv b, G.lipmanClosure_sup_zero b, ← hinv b']]
  obtain ⟨C, hC_pos, hC⟩ := G.exists_coord_ratio_bound_of_isConnected hG
  let Bmax : ℤ := ∑ j : ι, b' j; let M : ℤ := (C : ℤ) * Bmax + 1
  have hM_gt : ∀ j : ι, b' j < M := fun j ↦ by
    have hj : b' j ≤ Bmax := Finset.single_le_sum (fun k _ ↦ hb'_nn k) (Finset.mem_univ j)
    have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun k _ ↦ hb'_nn k
    have hC1 : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC_pos
    nlinarith
  let Mvec : ExceptionalCycle ι := fun _ ↦ M
  have h0M : (0 : ExceptionalCycle ι) ≤ Mvec := fun i ↦ by
    have := hb'_nn i; have := hM_gt i; dsimp only [Mvec]; linarith
  have hbM : b' ≤ Mvec := fun i ↦ (hM_gt i).le
  let box0 := Fintype.piFinset (fun i : ι ↦ Finset.Ico ((0 : ExceptionalCycle ι) i) (Mvec i))
  let boxB := Fintype.piFinset (fun i : ι ↦ Finset.Ico (b' i) (Mvec i))
  have hsub_box : boxB ⊆ box0 := fun l hl ↦ Fintype.mem_piFinset.mpr fun i ↦
    let hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hl i)
    Finset.mem_Ico.mpr ⟨(hb'_nn i).trans hi.1, hi.2⟩
  have hdiff_eq : ∑ l ∈ G.lipmanConeNotGe hG b', mobiusCoeff h l =
      ∑ l ∈ box0 \ boxB, mobiusCoeff h l := by
    refine Finset.sum_subset ?_ fun l hl hnot ↦ ?_
    · intro l hl; obtain ⟨hlS, hnot⟩ := (G.mem_lipmanConeNotGe hG b' l).mp hl
      have hl_nn : 0 ≤ l := (G.mem_lipmanCone_iff_isAntiNef.mp hlS).nonneg
      rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_Ico.mpr ⟨hl_nn i, ?_⟩,
        fun hge ↦ hnot fun i ↦ (Finset.mem_Ico.mp (hge i)).1⟩
      obtain ⟨j, hj⟩ : ∃ j : ι, l j < b' j := by by_contra hall; push Not at hall; exact hnot hall
      have hjB : l j ≤ Bmax :=
        hj.le.trans (Finset.single_le_sum (fun k _ ↦ hb'_nn k) (Finset.mem_univ j))
      have h1 := hC l hlS i j
      have h2 := mul_le_mul_of_nonneg_left hjB (Int.natCast_nonneg C); dsimp only [Mvec]; linarith
    · refine G.mobiusCoeff_eq_zero_of_not_mem_lipmanCone hinv fun hlS ↦ hnot ?_
      rw [Finset.mem_sdiff] at hl
      refine (G.mem_lipmanConeNotGe hG b' l).mpr ⟨hlS, fun hbl ↦ hl.2 (Fintype.mem_piFinset.mpr
        fun i ↦ Finset.mem_Ico.mpr ⟨hbl i,
          (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hl.1) i)).2⟩)⟩
  rw [hdiff_eq, Finset.sum_sdiff_eq_sub hsub_box]; dsimp only [box0, boxB]
  rw [sum_box_mobiusCoeff h h0M, sum_box_mobiusCoeff h hbM]
  have hcancel : ∀ J : Finset ι, J.Nonempty →
      h (fun i ↦ if i ∈ J then Mvec i else b' i) =
        h (fun i ↦ if i ∈ J then Mvec i else (0 : ExceptionalCycle ι) i) := fun J ⟨k, hk⟩ ↦ by
    let z : ExceptionalCycle ι := fun i ↦ if i ∈ J then Mvec i else (0 : ExceptionalCycle ι) i
    rw [hinv (fun i ↦ if i ∈ J then Mvec i else b' i), hinv z]; congr 1
    refine le_antisymm ?_ (G.lipmanClosure_mono fun i ↦ by
      dsimp only [z]; split_ifs <;> [exact le_rfl; exact hb'_nn i])
    refine G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone z) fun i ↦ ?_
    have hle := G.le_lipmanClosure z
    by_cases hi : i ∈ J; · simpa [z, hi] using hle i
    · simp only [hi, ↓reduceIte]
      have hkM : M ≤ G.lipmanClosure z k := by simpa [z, hk, Mvec] using hle k
      have hrat := hC (G.lipmanClosure z) (G.lipmanClosure_mem_lipmanCone z) k i
      have hbi : b' i ≤ Bmax := Finset.single_le_sum (fun j _ ↦ hb'_nn j) (Finset.mem_univ i)
      have hC_posZ : (0 : ℤ) < (C : ℤ) := by exact_mod_cast hC_pos
      nlinarith
  have hsplit : ∀ (f : Finset ι → ℤ),
      ∑ J : Finset ι, f J = f ∅ + ∑ J ∈ Finset.univ.erase ∅, f J := fun f ↦
    (Finset.add_sum_erase _ _ (Finset.mem_univ ∅)).symm
  rw [hsplit, hsplit, Finset.sum_congr rfl fun J hJ ↦ by
    rw [← hcancel J (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1)]]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte]
  rw [show (fun i : ι ↦ (0 : ExceptionalCycle ι) i) = 0 from rfl]; ring
/-- Difference formula on a connected resolution graph: if `h` factors through `G.lipmanClosure`
and `a ≤ b`, then `h b - h a = ∑_{l ∈ S, a ≤ l, ¬(b ≤ l)} mobiusCoeff h l`. -/
theorem sum_lipmanConeInterval_mobiusCoeff (G : ResolutionGraph ι) (hG : G.IsConnected)
    {h : ExceptionalCycle ι → ℤ} (hinv : ∀ l : ExceptionalCycle ι, h l = h (G.lipmanClosure l))
    {a b : ExceptionalCycle ι} (hab : a ≤ b) :
    ∑ l ∈ G.lipmanConeInterval hG a b, mobiusCoeff h l = h b - h a := by
  obtain ⟨hsub, hsdiff⟩ := G.lipmanConeInterval_eq_sdiff hG hab
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub, G.sum_lipmanConeNotGe_mobiusCoeff hG hinv b,
    G.sum_lipmanConeNotGe_mobiusCoeff hG hinv a]; ring
/-- General interval-sum formula (combinatorial core of Proposition `\label{PZ}`): if `h` is
computed from any series `p : ExceptionalCycle ι → ℤ` via `h l = ∑_{l' ∈ S, ¬(l ≤ l')} p l'`, then
for any `a ≤ b`, `h b - h a = ∑_{l' ∈ S, a ≤ l', ¬(b ≤ l')} p l'`. -/
theorem sum_lipmanConeInterval_eq_sub (G : ResolutionGraph ι) (hG : G.IsConnected)
    {h p : ExceptionalCycle ι → ℤ}
    (hp : ∀ l : ExceptionalCycle ι, h l = ∑ l' ∈ G.lipmanConeNotGe hG l, p l')
    {a b : ExceptionalCycle ι} (hab : a ≤ b) :
    h b - h a = ∑ l' ∈ G.lipmanConeInterval hG a b, p l' := by
  obtain ⟨hsub, hsdiff⟩ := G.lipmanConeInterval_eq_sdiff hG hab
  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub, hp b, hp a]
/-- Inverse of Lipman-cone Möbius inversion: if `h l = ∑_{l' ∈ S, ¬(l ≤ l')} p l'` for all `l`,
then `mobiusCoeff h l = p l` for every `l ∈ G.lipmanCone`. -/
theorem mobiusCoeff_of_sum_lipmanConeNotGe (G : ResolutionGraph ι) (hG : G.IsConnected)
    {h p : ExceptionalCycle ι → ℤ}
    (hp : ∀ l : ExceptionalCycle ι, h l = ∑ l' ∈ G.lipmanConeNotGe hG l, p l')
    {l : ExceptionalCycle ι} (hl : l ∈ G.lipmanCone) : mobiusCoeff h l = p l := by
  let U : Finset (ExceptionalCycle ι) := G.lipmanConeNotGe hG (l + reducedCycle Finset.univ)
  have hsum_I : ∀ I : Finset ι, h (l + reducedCycle I) =
        ∑ l' ∈ U, if ¬(l + reducedCycle I ≤ l') then p l' else 0 := fun I ↦ by
    rw [hp, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l'; simp only [Finset.mem_filter, mem_lipmanConeNotGe, U]
    refine ⟨fun ⟨hl'S, hnot⟩ ↦ ⟨⟨hl'S, fun hge ↦ hnot fun i ↦ ?_⟩, hnot⟩,
      fun ⟨⟨hl'S, _⟩, hnot⟩ ↦ ⟨hl'S, hnot⟩⟩
    have hi := hge i
    simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_univ, ↓reduceIte] at hi ⊢
    split_ifs <;> omega
  rw [mobiusCoeff_def]; simp_rw [hsum_I, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; obtain ⟨i₀⟩ := hG.nonempty
  have hlU : l ∈ U := (G.mem_lipmanConeNotGe hG _ l).mpr ⟨hl, fun hge ↦ by
    have hi := hge i₀
    simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_univ, ↓reduceIte] at hi; omega⟩
  rw [Finset.sum_eq_single l]
  · have hsplit : ∑ I : Finset ι,
          (-1 : ℤ) ^ I.card * (if ¬(l + reducedCycle I ≤ l) then p l else 0) =
        (∑ I : Finset ι, (-1 : ℤ) ^ I.card * p l) - p l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),
        ← Finset.add_sum_erase Finset.univ (fun I : Finset ι ↦ (-1 : ℤ) ^ I.card * p l)
          (Finset.mem_univ ∅)]
      have hempty : ¬(l + reducedCycle (∅ : Finset ι) ≤ l) ↔ False := by simp
      simp only [hempty, ↓reduceIte, mul_zero, zero_add, Finset.card_empty, pow_zero, one_mul]
      rw [show ∑ I ∈ Finset.univ.erase (∅ : Finset ι),
            (-1 : ℤ) ^ I.card * (if ¬(l + reducedCycle I ≤ l) then p l else 0) =
          ∑ I ∈ Finset.univ.erase (∅ : Finset ι), (-1 : ℤ) ^ I.card * p l from
        Finset.sum_congr rfl fun I hI ↦ by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
          have hnot : ¬(l + reducedCycle I ≤ l) := fun hge ↦ by
            have := hge i; simp only [Pi.add_apply, reducedCycle_apply, hi, ↓reduceIte] at this
            omega
          simp [hnot]]
      ring
    rw [hsplit, alternating_sum_eq_zero_of_pairing i₀ (fun _ : Finset ι ↦ p l) (fun _ _ ↦ rfl)]
    ring
  · intro l' _ hne; rw [neg_eq_zero]
    by_cases hle : l ≤ l'
    · obtain ⟨j, hj⟩ : ∃ j : ι, l j + 1 ≤ l' j := by
        by_contra hall; push Not at hall
        exact hne (funext fun i ↦ le_antisymm (by have := hall i; omega) (hle i))
      refine alternating_sum_eq_zero_of_pairing j
        (fun I ↦ if ¬(l + reducedCycle I ≤ l') then p l' else 0) fun I hjI ↦ ?_
      have hiff : (l + reducedCycle (insert j I) ≤ l') ↔ (l + reducedCycle I ≤ l') :=
        ⟨fun h i ↦ by
          have hi := h i; simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_insert] at hi ⊢
          by_cases hij : i = j; · subst hij; simp only [↓reduceIte, hjI] at hi ⊢; omega
          · simpa [hij] using hi,
        fun h i ↦ by
          by_cases hij : i = j
          · subst hij; simp only [Pi.add_apply, reducedCycle_apply, Finset.mem_insert_self,
              ↓reduceIte]; exact hj
          · simpa [hij] using h i⟩
      simp only [hiff]
    · have hall : ∀ I : Finset ι, ¬(l + reducedCycle I ≤ l') := fun I hge ↦
        hle fun i ↦ (le_add_of_nonneg_right (reducedCycle_nonneg I i)).trans (hge i)
      rw [show (∑ I : Finset ι, (-1 : ℤ) ^ I.card *
          (if ¬(l + reducedCycle I ≤ l') then p l' else 0)) =
          ∑ I : Finset ι, (-1 : ℤ) ^ I.card * p l' from
        Finset.sum_congr rfl fun I _ ↦ by simp [hall I]]
      exact alternating_sum_eq_zero_of_pairing i₀ (fun _ : Finset ι ↦ p l') (fun _ _ ↦ rfl)
  · exact fun hnot ↦ absurd hlU hnot
end TopologicalSpectrum
/-- The `A_2` resolution graph is connected. -/
theorem a2ResolutionGraph_isConnected : a2ResolutionGraph.IsConnected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj : a2ResolutionGraph.dualGraph.Adj 0 1 := by rw [dualGraph_adj]; decide
  fin_cases u <;> fin_cases v
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩
/-- Concrete non-vacuity witnesses on `a2ResolutionGraph` verifying:
* `cycleEuler_reducedCycle` on `Finset.univ` (`χ(E) = 1`, `edgeWeightSum = 1`);
* `IsEdgeSpecSol 2 1 (1 / 3) (2 / 3) (2 / 3)` (nontrivial edge congruence solution);
* `topSpectrumIco` and `topSpectrumIcc` for `F = ![1, 1]`, `β = 0` (`coeff 0 = -1`, `coeff 1 = 1`);
* `topSpectrumIco` for `F = ![2, 1]` and non-integral `Z = dualBasis 0 = ![2/3, 1/3]` (`coeff (2 /
3) = 1`, matching the jumping formula);
* Lipman-cone Möbius inversion for `h l = χ(lipmanClosure l)` (`mobiusCoeff h 0 = 1`, sum over
`lipmanConeNotGe ![1, 1]` equals `1`). -/
theorem exists_topologicalSpectrum_nonvacuity_witnesses :
    (a2ResolutionGraph.edgeWeightSum Finset.univ = 1 ∧ a2ResolutionGraph.cycleEuler (reducedCycle
      Finset.univ) = 1)
    ∧ IsEdgeSpecSol 2 1 (1 / 3) (2 / 3) (2 / 3) ∧
    ((a2ResolutionGraph.topSpectrumIco (![1, 1]) 0).coeff 0 = -1 ∧
      (a2ResolutionGraph.topSpectrumIcc (![1, 1]) 0).coeff 1 = 1)
    ∧
    (a2ResolutionGraph.topSpectrumIco (![2, 1]) (fractCycle (-a2ResolutionGraph.dualBasis 0))).coeff
    (2 / 3) = 1 ∧
    (mobiusCoeff (fun l ↦ a2ResolutionGraph.cycleEuler (a2ResolutionGraph.lipmanClosure l)) 0 = 1 ∧
      ∑ l ∈ a2ResolutionGraph.lipmanConeNotGe a2ResolutionGraph_isConnected (![1, 1]), mobiusCoeff
      (fun l ↦ a2ResolutionGraph.cycleEuler (a2ResolutionGraph.lipmanClosure l)) l = 1)
    := by
  have hF1_pos : ∀ v : Fin 2, 0 < (![1, 1] : ExceptionalCycle (Fin 2)) v := fun v ↦ by
    fin_cases v <;> decide
  have hF2_pos : ∀ v : Fin 2, 0 < (![2, 1] : ExceptionalCycle (Fin 2)) v := fun v ↦ by
    fin_cases v <;> decide
  have hedge : a2ResolutionGraph.edgeWeightSum Finset.univ = 1 := by
    rw [edgeWeightSum_def]; simp [Fin.sum_univ_two, a2ResolutionGraph_interMatrix]
  have heul : a2ResolutionGraph.cycleEuler (reducedCycle Finset.univ) = 1 := by
    rw [a2ResolutionGraph.cycleEuler_reducedCycle, hedge]; simp [a2ResolutionGraph_genus]
  have hsol : IsEdgeSpecSol 2 1 (1 / 3) (2 / 3) (2 / 3) := by
    have hgcd : Nat.gcd 2 1 = 1 := by decide
    have hfl : ⌊(4 / 3 : ℚ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [isEdgeSpecSol_iff, hgcd]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [show (((2 / 1 : ℕ) : ℚ) * (2 / 3 : ℚ)) = (4 / 3 : ℚ) by norm_num, Int.fract, hfl]
      norm_num
    · rw [show (((1 / 1 : ℕ) : ℚ) * (2 / 3 : ℚ)) = (2 / 3 : ℚ) by norm_num,
        Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  have hspec1_0 : (a2ResolutionGraph.topSpectrumIco (![1, 1]) 0).coeff 0 = -1 := by
    have h0 := a2ResolutionGraph.topSpectrumIcc_zero_coeff_zero hF1_pos
    rw [a2ResolutionGraph.topSpectrumIcc_coeff_of_ne_one _ _ (by norm_num : (0 : ℚ) ≠ 1)] at h0
    rw [h0, heul]
  have hspec1_1 : (a2ResolutionGraph.topSpectrumIcc (![1, 1]) 0).coeff 1 = 1 := by
    rw [a2ResolutionGraph.topSpectrumIcc_zero_coeff_one hF1_pos, heul]
    have hinter : a2ResolutionGraph.inter (![1, 1]) (reducedCycle Finset.univ) = -2 := by
      simp [inter_def, Fin.sum_univ_two, a2ResolutionGraph_interMatrix]
    omega
  have hspec2 : (a2ResolutionGraph.topSpectrumIco (![2, 1])
      (fractCycle (-a2ResolutionGraph.dualBasis 0))).coeff (2 / 3) = 1 := by
    have h := a2ResolutionGraph.topSpectrumIco_coeff_eq_jumpingFormula hF2_pos
      (a2ResolutionGraph.dualBasis_mem_dualLattice 0) (c := 2 / 3) (by norm_num) (by norm_num)
    dsimp only at h
    have hsupp : jumpSupport ((2 / 3 : ℚ) : ℝ) (ofCycle (![2, 1]))
        (a2ResolutionGraph.dualBasis 0) = Finset.univ := by
      ext v; simp only [mem_jumpSupport, Finset.mem_univ, iff_true,
        dualBasis_a2ResolutionGraph_zero, ofCycle_apply]
      fin_cases v <;> [exact ⟨2, by push_cast; norm_num⟩; exact ⟨1, by push_cast; norm_num⟩]
    have hΔ : fractCycle (a2ResolutionGraph.dualBasis 0 + (2 / 3 : ℚ) • ofCycle (![2, 1])) = 0 := by
      ext v; simp only [fractCycle_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofCycle_apply,
        dualBasis_a2ResolutionGraph_zero, Pi.zero_apply]
      fin_cases v
      · simpa only [Int.fract_intCast] using
          congrArg Int.fract (show _ = ((2 : ℤ) : ℚ) by norm_num)
      · simpa only [Int.fract_intCast] using
          congrArg Int.fract (show _ = ((1 : ℤ) : ℚ) by norm_num)
    have hinter2 : a2ResolutionGraph.inter (![2, 1]) (reducedCycle Finset.univ) = -3 := by
      simp [inter_def, Fin.sum_univ_two, a2ResolutionGraph_interMatrix]
    rw [hsupp, hΔ, a2ResolutionGraph.interQ_zero_left, hinter2, heul] at h
    apply Int.cast_injective (α := ℚ); norm_num at h ⊢; linarith
  let hfn : ExceptionalCycle (Fin 2) → ℤ :=
    fun l ↦ a2ResolutionGraph.cycleEuler (a2ResolutionGraph.lipmanClosure l)
  have hinv : ∀ l, hfn l = hfn (a2ResolutionGraph.lipmanClosure l) := fun l ↦ by simp [hfn]
  have h11_mem : (![1, 1] : ExceptionalCycle (Fin 2)) ∈ a2ResolutionGraph.lipmanCone := fun j ↦ by
    fin_cases j <;> simp [inter_def, Fin.sum_univ_two, a2ResolutionGraph_interMatrix]
  have hsum_mob : ∑ l ∈ a2ResolutionGraph.lipmanConeNotGe a2ResolutionGraph_isConnected (![1, 1]),
      mobiusCoeff hfn l = 1 := by
    rw [a2ResolutionGraph.sum_lipmanConeNotGe_mobiusCoeff a2ResolutionGraph_isConnected hinv]
    change a2ResolutionGraph.cycleEuler (a2ResolutionGraph.lipmanClosure (![1, 1])) -
      a2ResolutionGraph.cycleEuler (a2ResolutionGraph.lipmanClosure 0) = 1
    rw [(a2ResolutionGraph.lipmanClosure_eq_self_iff _).mpr h11_mem,
      show (![1, 1] : ExceptionalCycle (Fin 2)) = reducedCycle Finset.univ by
        ext i; fin_cases i <;> simp,
      heul, a2ResolutionGraph.lipmanClosure_zero, a2ResolutionGraph.cycleEuler_zero]
    rfl
  have hnotge_eq : a2ResolutionGraph.lipmanConeNotGe a2ResolutionGraph_isConnected (![1, 1]) =
      {0} := by
    ext l; simp only [mem_lipmanConeNotGe, Finset.mem_singleton]
    refine ⟨fun ⟨hlS, hnot⟩ ↦ by_contra fun hne ↦ hnot fun i ↦ ?_, fun hl ↦ hl ▸
      ⟨a2ResolutionGraph.zero_mem_lipmanCone, fun hge ↦ by have h0 := hge 0; simp at h0⟩⟩
    have hpos := a2ResolutionGraph.apply_pos_of_mem_lipmanCone_of_isConnected
      a2ResolutionGraph_isConnected hlS hne
    fin_cases i <;> dsimp only <;> [have := hpos 0; have := hpos 1] <;> simp <;> omega
  have hmob0 : mobiusCoeff hfn 0 = 1 := by
    rw [hnotge_eq, Finset.sum_singleton] at hsum_mob; exact hsum_mob
  exact ⟨⟨hedge, heul⟩, hsol, ⟨hspec1_0, hspec1_1⟩, hspec2, ⟨hmob0, hsum_mob⟩⟩
section UntwistedSpectrumPositivity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma inter_reducedCycle_right (G : ResolutionGraph ι) (x : ExceptionalCycle ι)
    (B : Finset ι) : G.inter x (reducedCycle B) = ∑ v ∈ B, G.inter x (basisCycle v) :=
  Int.cast_injective (α := ℚ) <| by
    rw [← G.interQ_ofCycle, ofCycle_reducedCycle_eq_sum, G.interQ_sum_right, Int.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ G.interQ_ofCycle x (basisCycle v)
private lemma topSpectrumIcc_zero_eq_neg_inter_floor (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v, 0 < F v) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let B := jumpSupport (c : ℝ) (ofCycle F) 0
    (G.topSpectrumIcc F 0).coeff c =
      -G.inter (floorCycle (c • ofCycle F)) (reducedCycle B) - G.cycleEuler (reducedCycle B) := by
  intro B; have h := G.topSpectrumIcc_coeff_eq_jumpingFormula hFpos G.dualLattice.zero_mem hc0 hc1
  dsimp only at h; rw [show fractCycle (-(0 : ι → ℚ)) = 0 by ext; simp, zero_add] at h
  have hfr : fractCycle (c • ofCycle F) = c • ofCycle F - ofCycle (floorCycle (c • ofCycle F)) := by
    have hf := ofCycle_floorCycle_add_fractCycle (c • ofCycle F)
    ext v; have hv := congrFun hf v; simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢; linarith
  rw [hfr, G.interQ_sub_left, G.interQ_smul_left, G.interQ_ofCycle, G.interQ_ofCycle] at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)
/-- For connected `G` and nonzero `F ∈ G.lipmanCone`, `G.topSpectrumIcc F 0` is nonnegative (shifted
by `+1` at `0`) with constant conjugate-pair sums at `k/d` and `(d - k)/d`. -/
theorem topSpectrumIcc_zero_nonneg_and_pair (G : ResolutionGraph ι) (hconn : G.IsConnected)
    {F : ExceptionalCycle ι} (hF : F ∈ G.lipmanCone) (hFne : F ≠ 0) :
    0 ≤ 1 + (G.topSpectrumIcc F 0).coeff 0 ∧ 0 ≤ (G.topSpectrumIcc F 0).coeff 1 ∧
      (∀ c : ℚ, 0 < c → c < 1 → 0 ≤ (G.topSpectrumIcc F 0).coeff c) ∧
      (∀ d : ℕ, 3 ≤ d → ∀ k, 0 < k → k < d → k.Coprime d →
        (G.topSpectrumIcc F 0).coeff ((k : ℚ) / d) +
        (G.topSpectrumIcc F 0).coeff (((d - k : ℕ) : ℚ) / d) = (G.topSpectrumIcc F 0).coeff
          ((1 : ℚ) / d) + (G.topSpectrumIcc F 0).coeff (((d - 1 : ℕ) : ℚ) / d)) := by
  classical
  have hFpos := G.apply_pos_of_mem_lipmanCone_of_isConnected hconn hF hFne
  have : Nonempty ι := hconn.nonempty
  have : Nonempty ((Finset.univ : Finset ι) : Set ι) := ⟨⟨hconn.nonempty.some, by simp⟩⟩
  have huniv_conn : (G.dualGraph.induce ((Finset.univ : Finset ι) : Set ι)).Connected :=
    ⟨fun x y ↦ by
      obtain ⟨p⟩ := (G.isConnected_iff.mp hconn).1 x.1 y.1
      have hl : ∀ a b, G.dualGraph.Walk a b →
          (G.dualGraph.induce ((Finset.univ : Finset ι) : Set ι)).Reachable
            ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a)⟩
            ⟨b, Finset.mem_coe.mpr (Finset.mem_univ b)⟩ := by
        intro a b q; induction q with
        | nil => exact .refl _
        | @cons u v _ hadj _ ihr =>
          have hadj' : (G.dualGraph.induce ((Finset.univ : Finset ι) : Set ι)).Adj
              ⟨u, by simp⟩ ⟨v, by simp⟩ := hadj
          exact hadj'.reachable.trans ihr
      exact hl x.1 y.1 p⟩
  have heul_univ := G.cycleEuler_reducedCycle_le_one Finset.univ_nonempty huniv_conn.preconnected
  have hF_neg : G.inter F (reducedCycle Finset.univ) ≤ -1 := by
    rw [inter_reducedCycle_right]; by_contra hgt
    have hall : ∀ v, G.inter F (basisCycle v) = 0 := fun v ↦ le_antisymm (hF v) <| by
      have hs := Finset.sum_le_sum_of_subset_of_nonpos
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ v)) fun u _ _ ↦ hF u
      simp only [Finset.sum_singleton] at hs; omega
    exact (G.inter_self_neg hFne).ne (by rw [G.inter_eq_sum_inter_basisCycle]; simp [hall])
  have hpair : ∀ {d k : ℕ}, 3 ≤ d → 0 < k → k < d → k.Coprime d →
      let Bd := Finset.univ.filter fun v : ι ↦ (d : ℤ) ∣ F v
      (G.topSpectrumIcc F 0).coeff ((k : ℚ) / d) +
        (G.topSpectrumIcc F 0).coeff (((d - k : ℕ) : ℚ) / d) =
        -G.inter (F - reducedCycle (Finset.univ \ Bd)) (reducedCycle Bd) -
          2 * G.cycleEuler (reducedCycle Bd) := fun {d k} _ _ hkl hkc ↦ by
    intro Bd; have hdQ : (0 : ℚ) < d := by positivity
    have hj : ∀ {m : ℕ}, m.Coprime d → jumpSupport (((m : ℚ) / d : ℚ) : ℝ) (ofCycle F) 0 = Bd :=
      fun {m} hmc ↦ by
        ext v; simp only [Bd, mem_jumpSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Pi.zero_apply, Rat.cast_zero, add_zero, ofCycle_apply]
        refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨(m : ℤ) * q, ?_⟩⟩
        · have hqQ : (m : ℚ) / d * F v = q := by exact_mod_cast hq
          exact (Nat.coprime_comm.mp hmc).isCoprime.dvd_of_dvd_mul_left
            ⟨q, by exact_mod_cast (by field_simp at hqQ; linarith : (m : ℚ) * F v = d * q)⟩
        · exact_mod_cast (show (m : ℚ) / d * F v = ((m : ℤ) * q : ℤ) by
            rw [hq]; push_cast; field_simp)
    have hkc' : (d - k).Coprime d := (Nat.coprime_self_sub_left hkl.le).mpr hkc
    have hb : ∀ {m : ℕ}, m < d → 0 ≤ (m : ℚ) / d ∧ (m : ℚ) / d ≤ 1 := fun hl ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hdQ.le, ((div_lt_one hdQ).mpr (Nat.cast_lt.mpr hl)).le⟩
    rw [topSpectrumIcc_zero_eq_neg_inter_floor G hFpos (hb hkl).1 (hb hkl).2,
      topSpectrumIcc_zero_eq_neg_inter_floor G hFpos (hb (by omega)).1 (hb (by omega)).2,
      hj hkc, hj hkc']
    have hfl : floorCycle (((k : ℚ) / d) • ofCycle F) +
        floorCycle ((((d - k : ℕ) : ℚ) / d) • ofCycle F) = F - reducedCycle (Finset.univ \ Bd) := by
      ext u; simp only [Pi.add_apply, Pi.sub_apply, floorCycle_apply, Pi.smul_apply, smul_eq_mul,
        ofCycle_apply, reducedCycle_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hsQ : ((d - k : ℕ) : ℚ) / d * F u = F u - (k : ℚ) / d * F u := by
        rw [Nat.cast_sub hkl.le]; field_simp
      by_cases hu : u ∈ Bd
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hu).2
        have h1 : (k : ℚ) / d * F u = ((k : ℤ) * q : ℤ) := by rw [hq]; push_cast; field_simp
        simp only [hu, not_true_eq_false, ↓reduceIte, sub_zero, hsQ, h1,
          show (F u : ℚ) - ((k : ℤ) * q : ℤ) = ((F u - (k : ℤ) * q : ℤ) : ℚ) by push_cast; rfl,
          Int.floor_intCast]; omega
      · set r : ℚ := (k : ℚ) / d * F u
        have hlt_r : (⌊r⌋ : ℚ) < r := lt_of_le_of_ne (Int.floor_le r) fun heq ↦ hu <| by
          rw [← hj hkc, mem_jumpSupport]
          exact ⟨⌊r⌋, by simpa [r, ofCycle_apply] using congrArg (Rat.cast : ℚ → ℝ) heq.symm⟩
        have hr_lt := Int.lt_floor_add_one r
        have hfl2 : ⌊(F u : ℚ) - r⌋ = F u - ⌊r⌋ - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        simp only [hu, not_false_eq_true, ↓reduceIte, hsQ, hfl2]; omega
    have hi := G.inter_add_left (floorCycle (((k : ℚ) / d) • ofCycle F))
      (floorCycle ((((d - k : ℕ) : ℚ) / d) • ofCycle F)) (reducedCycle Bd)
    rw [hfl] at hi; omega
  refine ⟨by rw [G.topSpectrumIcc_zero_coeff_zero hFpos]; omega,
    by rw [G.topSpectrumIcc_zero_coeff_one hFpos]; omega, fun c hc0 hc1 ↦ ?_,
    fun d hd k hkp hkl hkc ↦ by
      have h1 := hpair hd Nat.one_pos (by omega) (Nat.coprime_one_left d)
      rw [Nat.cast_one] at h1; exact (hpair hd hkp hkl hkc).trans h1.symm⟩
  rw [topSpectrumIcc_zero_eq_neg_inter_floor G hFpos hc0.le hc1.le]
  set B := jumpSupport (c : ℝ) (ofCycle F) 0; set L := floorCycle (c • ofCycle F)
  have hfB : ∀ u, Int.fract (c * (F u : ℚ)) = 0 ↔ u ∈ B := fun u ↦ by
    simp only [B, mem_jumpSupport, Pi.zero_apply, Rat.cast_zero, add_zero, ofCycle_apply, Int.fract]
    exact ⟨fun h ↦ ⟨⌊c * F u⌋, by exact_mod_cast (show c * F u = ⌊c * F u⌋ by linarith)⟩,
      fun ⟨k, hk⟩ ↦ by rw [show c * F u = (k : ℚ) by exact_mod_cast hk, Int.floor_intCast,
        sub_self]⟩
  have hcneg : ∀ C ⊆ B, C.Nonempty → (∀ u ∈ C, ∀ v ∈ B, G.dualGraph.Adj u v → v ∈ C) →
      G.inter L (reducedCycle C) ≤ -1 := fun C hCB ⟨v₀, hv₀⟩ hcl ↦ by
    have hexp : (G.inter L (reducedCycle C) : ℚ) = c * G.inter F (reducedCycle C) -
        ∑ u : ι, Int.fract (c * F u) * G.inter (basisCycle u) (reducedCycle C) := by
      have hL : ofCycle L = c • ofCycle F - fractCycle (c • ofCycle F) := by
        have hf := ofCycle_floorCycle_add_fractCycle (c • ofCycle F)
        ext u; have hu := congrFun hf u; simp only [L, Pi.add_apply, Pi.sub_apply] at hu ⊢; linarith
      rw [← G.interQ_ofCycle, hL, G.interQ_sub_left, G.interQ_smul_left, G.interQ_ofCycle,
        show fractCycle (c • ofCycle F) = ∑ u : ι, Int.fract (c * F u) • ofCycle (basisCycle u) by
          ext; simp [fractCycle_apply, ofCycle_apply, basisCycle_apply, smul_eq_mul],
        G.interQ_sum_left]; congr 1
      exact Finset.sum_congr rfl fun u _ ↦ by rw [G.interQ_smul_left, G.interQ_ofCycle]
    have hFC : G.inter F (reducedCycle C) ≤ 0 := by
      rw [inter_reducedCycle_right]; exact Finset.sum_nonpos fun v _ ↦ hF v
    have htn : ∀ u, 0 ≤ Int.fract (c * F u) * (G.inter (basisCycle u) (reducedCycle C) : ℚ) :=
      fun u ↦ if huB : u ∈ B then by rw [(hfB u).mpr huB, zero_mul]
        else mul_nonneg (Int.fract_nonneg _) <| by
          have hu : u ∉ C := fun h ↦ huB (hCB h)
          exact_mod_cast (show 0 ≤ G.inter (basisCycle u) (reducedCycle C) by
            rw [inter_reducedCycle_right]; refine Finset.sum_nonneg fun v hv ↦ ?_
            rw [G.inter_symm, G.inter_basisCycle_right]; simp only [basisCycle_apply]
            rw [Finset.sum_eq_single v (fun _ _ h ↦ by rw [ite_eq_right h, zero_mul]) (by simp),
              ite_eq_left rfl, one_mul]; exact G.interMatrix_offDiag_nonneg v u fun h ↦ hu (h ▸ hv))
    have hFC_le : c * (G.inter F (reducedCycle C) : ℚ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0.le (by exact_mod_cast hFC)
    have hs_nn := Finset.sum_nonneg fun (u : ι) (_ : u ∈ Finset.univ) ↦ htn u
    have hle0 : G.inter L (reducedCycle C) ≤ 0 := by
      exact_mod_cast (by linarith [hexp] : (G.inter L (reducedCycle C) : ℚ) ≤ 0)
    refine Int.le_sub_one_of_lt (lt_of_le_of_ne hle0 fun h0 ↦ ?_)
    have h0Q : (G.inter L (reducedCycle C) : ℚ) = 0 := by exact_mod_cast h0
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ htn u).mp
      (le_antisymm (by linarith [hexp]) hs_nn)
    have hCu : C = Finset.univ := by
      by_contra hne
      obtain ⟨w, hw⟩ : (Finset.univ \ C).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦
        hne (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))
      obtain ⟨p⟩ := (G.isConnected_iff.mp hconn).1 v₀ w
      have hea : ∃ x ∈ C, ∃ y ∉ C, G.dualGraph.Adj x y := by
        have hwC := (Finset.mem_sdiff.mp hw).2; clear hs0 hexp h0 h0Q hw
        induction p with
        | nil => exact absurd hv₀ hwC
        | @cons a b _ hadj _ ihr => exact if hb : b ∈ C then ihr hb hwC else ⟨a, hv₀, b, hb, hadj⟩
      obtain ⟨x, hxC, y, hyC, hadj⟩ := hea
      have hfp : 0 < Int.fract (c * F y) := lt_of_le_of_ne (Int.fract_nonneg _)
        (Ne.symm fun h ↦ hyC (hcl x hxC y ((hfB y).mp h) hadj))
      have hip : 1 ≤ G.inter (basisCycle y) (reducedCycle C) := by
        rw [inter_reducedCycle_right, Finset.sum_congr rfl fun v _ ↦
          show G.inter (basisCycle y) (basisCycle v) = G.interMatrix v y by
            rw [G.inter_symm, G.inter_basisCycle_right]
            simp [basisCycle_apply, G.interMatrix_isSymm.apply]]
        have := ((G.dualGraph_adj x y).mp hadj).2
        have := Finset.single_le_sum (f := fun v ↦ G.interMatrix v y)
          (fun v hv ↦ G.interMatrix_offDiag_nonneg v y fun h ↦ hyC (h ▸ hv)) hxC; omega
      rcases mul_eq_zero.mp (hs0 y (Finset.mem_univ y)) with hf0 | hi0
      · linarith
      · have : G.inter (basisCycle y) (reducedCycle C) = 0 := by exact_mod_cast hi0
        omega
    have : G.inter F (reducedCycle C) = 0 := by
      have : c * (G.inter F (reducedCycle C) : ℚ) = 0 := by linarith [hexp]
      exact_mod_cast (mul_eq_zero.mp this).resolve_left hc0.ne'
    rw [hCu] at this; omega
  suffices ∀ n, ∀ S : Finset ι, S.card = n → S ⊆ B →
      (∀ u ∈ S, ∀ v ∈ B, G.dualGraph.Adj u v → v ∈ S) →
      0 ≤ -G.inter L (reducedCycle S) - G.cycleEuler (reducedCycle S) from
    this B.card B rfl Finset.Subset.rfl fun _ _ _ hv _ ↦ hv
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSB hcl; rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp [reducedCycle_empty, G.inter_zero_right, G.cycleEuler_zero]
    let HS := G.dualGraph.induce (S : Set ι)
    let C := (S.attach.filter fun x ↦ HS.Reachable ⟨v₀, hv₀⟩ x).map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hmC : ∀ v, v ∈ C ↔ ∃ hv : v ∈ S, HS.Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩ := fun _ ↦ by simp [C]
    have hv₀C : v₀ ∈ C := (hmC v₀).mpr ⟨hv₀, .refl _⟩
    have hCS : C ⊆ S := fun v hv ↦ ((hmC v).mp hv).1
    have hCcl : ∀ u ∈ C, ∀ v ∈ B, G.dualGraph.Adj u v → v ∈ C := fun u hu v hvB hadj ↦
      let ⟨huS, hr⟩ := (hmC u).mp hu
      (hmC v).mpr ⟨hcl u huS v hvB hadj, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    let S' := S \ C
    have hred : reducedCycle S = reducedCycle C + reducedCycle S' := by
      rw [← Finset.union_sdiff_of_subset hCS]; ext i
      simp only [reducedCycle_apply, Pi.add_apply, Finset.mem_union]
      by_cases hi : i ∈ C <;> simp [S', hi]
    have hi0 : G.inter (reducedCycle C) (reducedCycle S') = 0 := by
      rw [inter_reducedCycle_right]; refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨hvS, hvC⟩ := Finset.mem_sdiff.mp hv
      rw [G.inter_symm, inter_reducedCycle_right]; refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ v := fun h ↦ hvC (h ▸ hu)
      have h0 := le_antisymm (not_lt.mp fun hp ↦ hvC (hCcl u hu v (hSB hvS)
        ((G.dualGraph_adj u v).mpr ⟨hne, hp⟩))) (G.interMatrix_offDiag_nonneg u v hne)
      rw [G.inter_symm, G.inter_basisCycle_right]; simp [basisCycle_apply, h0]
    have hCc : (G.dualGraph.induce (C : Set ι)).Connected := by
      have : Nonempty (C : Set ι) := ⟨⟨v₀, hv₀C⟩⟩
      have lift : ∀ z : C, (G.dualGraph.induce (C : Set ι)).Reachable ⟨v₀, hv₀C⟩ z := fun z ↦ by
        obtain ⟨hzS, ⟨p⟩⟩ := (hmC z.1).mp z.2
        have hp : ∀ (a b : S), HS.Walk a b → ∀ ha : a.1 ∈ C,
            ∃ hb : b.1 ∈ C, (G.dualGraph.induce (C : Set ι)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q; induction q with
          | nil => exact fun ha ↦ ⟨ha, .refl _⟩
          | @cons x y _ hadj _ ihr =>
            intro hx; have hy := hCcl x.1 hx y.1 (hSB y.2) hadj; obtain ⟨hw, hr⟩ := ihr hy
            have hadjC : (G.dualGraph.induce (C : Set ι)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
            exact ⟨hw, hadjC.reachable.trans hr⟩
        exact (hp ⟨v₀, hv₀⟩ ⟨z.1, hzS⟩ p hv₀C).2
      exact ⟨fun x y ↦ (lift x).symm.trans (lift y)⟩
    have hS'lt : S'.card < n := by
      have hca : C.card + S'.card = n := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hCS, hcard]
      have := Finset.card_pos.mpr ⟨v₀, hv₀C⟩; omega
    have := ih S'.card hS'lt S' rfl (Finset.sdiff_subset.trans hSB) fun u hu v hvB hadj ↦ by
      obtain ⟨huS, huC⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨hcl u huS v hvB hadj, fun hvC ↦ huC (hCcl v hvC u (hSB huS)
        hadj.symm)⟩
    have := hcneg C (hCS.trans hSB) ⟨v₀, hv₀C⟩ hCcl
    have := G.cycleEuler_reducedCycle_le_one ⟨v₀, hv₀C⟩ hCc.preconnected
    rw [hred, G.inter_add_right, G.cycleEuler_add, hi0]; omega
end UntwistedSpectrumPositivity
end AlgebraicGeometry.ResolutionGraph
