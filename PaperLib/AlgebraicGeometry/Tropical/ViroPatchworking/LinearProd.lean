module

public import PaperLib.AlgebraicGeometry.Tropical.ViroPatchworking.Theorem

/-!
# Products of Viro Linear Factors and Subdivision Witnesses

Lower convex hulls of products of powers of linear Viro factors `∏ j, (1 + t^{α_j} X)^{d_j}`,
monomial shifts of lower-hull subdivisions, and nontrivial positive and negative witnesses:

1. **Products of Viro linear factors**: `AlgebraicGeometry.viroLinearProd`,
   `AlgebraicGeometry.viroLinearProdSubdivision`, `AlgebraicGeometry.ViroSubdivision.shift`,
   `AlgebraicGeometry.isLowerHull_viroLinearProd`, and
   `AlgebraicGeometry.isLowerHull_single_mul_viroLinearProd`.
2. **Nontrivial witnesses**:
   `AlgebraicGeometry.exists_isLowerHull_and_hasOppositeSignBinomialFacials` and
   `AlgebraicGeometry.exists_not_isConvex_and_not_hasOppositeSignBinomialFacials`.

## Main declarations

- `AlgebraicGeometry.viroLinearProd`, `AlgebraicGeometry.viroLinearProdSubdivision`
- `AlgebraicGeometry.ViroSubdivision.shift`
- `AlgebraicGeometry.isLowerHull_viroLinearProd`,
  `AlgebraicGeometry.isLowerHull_single_mul_viroLinearProd`
- `AlgebraicGeometry.exists_isLowerHull_and_hasOppositeSignBinomialFacials`,
  `AlgebraicGeometry.exists_not_isConvex_and_not_hasOppositeSignBinomialFacials`
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Lower Convex Hull of Products of Viro Linear Factors -/

section LinearFactorProducts

private lemma filter_lt_succ_eq_insert {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun j : Fin k ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter fun j : Fin k ↦ j.1 < i.castSucc.1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega

/-- Product of powers of linear Viro factors `∏ j : Fin k, (1 + t^{α_j} X)^{d_j}`. -/
noncomputable def viroLinearProd {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) : ViroFamily :=
  ∏ j : Fin k, viroLinearFactor (α j) ^ d j

lemma viroLinearProd_def {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) :
    viroLinearProd α d = ∏ j : Fin k, viroLinearFactor (α j) ^ d j := rfl

@[simp, grind =] lemma viroLinearProd_zero (α : Fin 0 → ℝ) (d : Fin 0 → ℕ) :
    viroLinearProd α d = 1 := by simp [viroLinearProd_def]

lemma viroLinearProd_succ {k : ℕ} (α : Fin (k + 1) → ℝ) (d : Fin (k + 1) → ℕ) :
    viroLinearProd α d =
      viroLinearProd (fun j : Fin k ↦ α j.castSucc) (fun j : Fin k ↦ d j.castSucc) *
        viroLinearFactor (α (Fin.last k)) ^ d (Fin.last k) := Fin.prod_univ_castSucc _

/-- Canonical lower-hull subdivision of `∏ j : Fin k, (1 + t^{α_j} X)^{d_j}` with vertices
`p_s = ∑_{j < s} d_j` and `h_s = ∑_{j < s} d_j α_j`. -/
noncomputable def viroLinearProdSubdivision {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) :
    ViroSubdivision k where
  p s := ∑ j : Fin k with j.1 < s.1, d j
  h s := ∑ j : Fin k with j.1 < s.1, (d j : ℝ) * α j

@[simp, grind =] lemma viroLinearProdSubdivision_p_zero {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) :
    (viroLinearProdSubdivision α d).p 0 = 0 := by simp [viroLinearProdSubdivision]

@[simp, grind =] lemma viroLinearProdSubdivision_h_zero {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) :
    (viroLinearProdSubdivision α d).h 0 = 0 := by simp [viroLinearProdSubdivision]

lemma viroLinearProdSubdivision_p_succ {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) (j : Fin k) :
    (viroLinearProdSubdivision α d).p j.succ =
      (viroLinearProdSubdivision α d).p j.castSucc + d j := by
  dsimp only [viroLinearProdSubdivision]
  rw [filter_lt_succ_eq_insert, Finset.sum_insert (by simp), add_comm]

lemma viroLinearProdSubdivision_h_succ {k : ℕ} (α : Fin k → ℝ) (d : Fin k → ℕ) (j : Fin k) :
    (viroLinearProdSubdivision α d).h j.succ =
      (viroLinearProdSubdivision α d).h j.castSucc + (d j : ℝ) * α j := by
  dsimp only [viroLinearProdSubdivision]
  rw [filter_lt_succ_eq_insert, Finset.sum_insert (by simp), add_comm]

lemma viroLinearProdSubdivision_p_castSucc {k : ℕ} (α : Fin (k + 1) → ℝ) (d : Fin (k + 1) → ℕ)
    (s : Fin (k + 1)) : (viroLinearProdSubdivision α d).p s.castSucc =
      (viroLinearProdSubdivision (fun r : Fin k ↦ α r.castSucc)
        (fun r : Fin k ↦ d r.castSucc)).p s := by
  dsimp only [viroLinearProdSubdivision]; simp only [Finset.sum_filter, Fin.sum_univ_castSucc]
  rw [ite_eq_right_iff.mpr fun h ↦ by simp at h; omega, add_zero]; rfl

lemma viroLinearProdSubdivision_h_castSucc {k : ℕ} (α : Fin (k + 1) → ℝ) (d : Fin (k + 1) → ℕ)
    (s : Fin (k + 1)) : (viroLinearProdSubdivision α d).h s.castSucc =
      (viroLinearProdSubdivision (fun r : Fin k ↦ α r.castSucc)
        (fun r : Fin k ↦ d r.castSucc)).h s := by
  dsimp only [viroLinearProdSubdivision]; simp only [Finset.sum_filter, Fin.sum_univ_castSucc]
  rw [ite_eq_right_iff.mpr fun h ↦ by simp at h; omega, add_zero]; rfl

lemma viroLinearProdSubdivision_slope {k : ℕ} (α : Fin k → ℝ) {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (j : Fin k) : (viroLinearProdSubdivision α d).slope j = α j := by
  rw [ViroSubdivision.slope_def, viroLinearProdSubdivision_p_succ, viroLinearProdSubdivision_h_succ]
  have hp : (((viroLinearProdSubdivision α d).p j.castSucc + d j : ℕ) : ℝ) -
      ((viroLinearProdSubdivision α d).p j.castSucc : ℝ) = (d j : ℝ) := by push_cast; ring
  rw [hp, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hd j).ne')]

lemma isConvex_viroLinearProdSubdivision {k : ℕ} {α : Fin k → ℝ} (hα : StrictMono α)
    {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) : (viroLinearProdSubdivision α d).IsConvex :=
  ⟨Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    rw [viroLinearProdSubdivision_p_succ]; exact Nat.lt_add_of_pos_right (hd j),
   fun i j hij ↦ by
    rw [viroLinearProdSubdivision_slope α hd i, viroLinearProdSubdivision_slope α hd j]
    exact hα hij⟩

/-- Shifts a `ViroSubdivision k` by a constant horizontal offset `p₀` and vertical offset `h₀`. -/
def ViroSubdivision.shift {k : ℕ} (S : ViroSubdivision k) (p₀ : ℕ) (h₀ : ℝ) :
    ViroSubdivision k where
  p s := p₀ + S.p s
  h s := h₀ + S.h s

@[simp, grind =] lemma ViroSubdivision.shift_p {k : ℕ} (S : ViroSubdivision k) (p₀ : ℕ) (h₀ : ℝ)
    (s : Fin (k + 1)) : (S.shift p₀ h₀).p s = p₀ + S.p s := rfl

@[simp, grind =] lemma ViroSubdivision.shift_h {k : ℕ} (S : ViroSubdivision k) (p₀ : ℕ) (h₀ : ℝ)
    (s : Fin (k + 1)) : (S.shift p₀ h₀).h s = h₀ + S.h s := rfl

@[simp, grind =] lemma ViroSubdivision.shift_slope {k : ℕ} (S : ViroSubdivision k) (p₀ : ℕ)
    (h₀ : ℝ) (i : Fin k) : (S.shift p₀ h₀).slope i = S.slope i := by
  rw [ViroSubdivision.slope_def, ViroSubdivision.slope_def, shift_p, shift_p, shift_h, shift_h]
  push_cast; congr 1 <;> ring

lemma ViroSubdivision.shift_edgeHeight {k : ℕ} (S : ViroSubdivision k) (p₀ : ℕ) (h₀ : ℝ)
    (i : Fin k) (x : ℝ) : (S.shift p₀ h₀).edgeHeight i ((p₀ : ℝ) + x) = h₀ + S.edgeHeight i x := by
  rw [edgeHeight_eq_sub_castSucc, edgeHeight_eq_sub_castSucc, shift_p, shift_h, shift_slope]
  push_cast; ring

private lemma coeff_mul_unique_pair {f g : ViroFamily} {pq₁ pq₂ pq : ℕ × ℝ} (hsum : pq₁ + pq₂ = pq)
    (huniq : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support, a + b = pq → a = pq₁ ∧ b = pq₂) :
    (f * g).coeff pq = f.coeff pq₁ * g.coeff pq₂ := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  by_cases ha : pq₁ ∈ f.coeff.support
  · rw [Finset.sum_eq_single pq₁]
    · rw [Finsupp.sum]
      by_cases hb : pq₂ ∈ g.coeff.support
      · rw [Finset.sum_eq_single pq₂]
        · simp [hsum]
        · intro b hb' hne
          exact ite_eq_right_iff.mpr fun h ↦ (hne (huniq pq₁ ha b hb' h).2).elim
        · intro hnot; exact (hnot hb).elim
      · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
        exact Finset.sum_eq_zero fun b hb' ↦
          ite_eq_right_iff.mpr fun h ↦ (hb ((huniq pq₁ ha b hb' h).2 ▸ hb')).elim
    · intro a ha' hne; rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun b hb' ↦
        ite_eq_right_iff.mpr fun h ↦ (hne (huniq a ha' b hb' h).1).elim
    · intro hnot; exact (hnot ha).elim
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    exact Finset.sum_eq_zero fun a ha' ↦ Finset.sum_eq_zero fun b hb' ↦
      ite_eq_right_iff.mpr fun h ↦ (ha ((huniq a ha' b hb' h).1 ▸ ha')).elim

private lemma viroLinearProd_top_line_le {k : ℕ} {α : Fin k → ℝ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) {β : ℝ} (hβ : ∀ j, α j < β)
    (hLH : (viroLinearProdSubdivision α d).IsLowerHull (viroLinearProd α d))
    {pq : ℕ × ℝ} (hpq : pq ∈ (viroLinearProd α d).coeff.support) :
    (viroLinearProdSubdivision α d).h (Fin.last k) +
        β * ((pq.1 : ℝ) - ((viroLinearProdSubdivision α d).p (Fin.last k) : ℝ)) ≤ pq.2 ∧
      (pq.2 = (viroLinearProdSubdivision α d).h (Fin.last k) +
          β * ((pq.1 : ℝ) - ((viroLinearProdSubdivision α d).p (Fin.last k) : ℝ)) →
        pq.1 = (viroLinearProdSubdivision α d).p (Fin.last k)) := by
  have hp_le := (hLH.2.1 pq hpq).2
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hp0 : pq.1 = 0 := by
      have : (viroLinearProdSubdivision α d).p (Fin.last 0) = 0 :=
        viroLinearProdSubdivision_p_zero α d
      omega
    have hmem0 : ((viroLinearProdSubdivision α d).p 0, pq.2) ∈
        (viroLinearProd α d).coeff.support := by
      have heq : ((viroLinearProdSubdivision α d).p 0, pq.2) = pq :=
        Prod.ext (by rw [viroLinearProdSubdivision_p_zero, hp0]) rfl
      rwa [heq]
    have hq0 : (0 : ℝ) ≤ pq.2 := by
      simpa [viroLinearProdSubdivision_h_zero] using hLH.2.2.1 pq.2 hmem0
    change (viroLinearProdSubdivision α d).h 0 +
      β * ((pq.1 : ℝ) - ((viroLinearProdSubdivision α d).p 0 : ℝ)) ≤ pq.2 ∧ _
    simp [hp0, hq0]
  · let j : Fin k := ⟨k - 1, by omega⟩
    have hedge := (hLH.2.2.2.1 j pq hpq).1
    rw [ViroSubdivision.edgeHeight_eq_sub_succ (hLH.1.p_castSucc_lt_succ j),
      show j.succ = Fin.last k from Fin.ext (by simp [j]; omega),
      viroLinearProdSubdivision_slope α hd j] at hedge
    have hlt := hβ j
    have : (pq.1 : ℝ) ≤ ((viroLinearProdSubdivision α d).p (Fin.last k) : ℝ) :=
      Nat.cast_le.mpr hp_le
    refine ⟨by nlinarith, fun heq ↦ by_contra fun hne ↦ ?_⟩
    have : (pq.1 : ℝ) < ((viroLinearProdSubdivision α d).p (Fin.last k) : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_ne hp_le hne)
    nlinarith

/-- **Product-of-linear-factors lower hull**: for strictly increasing exponents `α : Fin k → ℝ`
and positive multiplicities `d : Fin k → ℕ`, `viroLinearProdSubdivision α d` is the lower convex
hull subdivision of `viroLinearProd α d`, with coefficient `1` at every vertex `(p_s, h_s)` and
exact binomial coefficient `d_j.choose r` at `(p_j + r, h_j + r * α_j)` along the `j`-th edge. -/
theorem isLowerHull_viroLinearProd {k : ℕ} {α : Fin k → ℝ} (hα : StrictMono α)
    {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) :
    (viroLinearProdSubdivision α d).IsLowerHull (viroLinearProd α d) ∧
      (∀ s : Fin (k + 1),
        (viroLinearProd α d).coeff ((viroLinearProdSubdivision α d).p s,
          (viroLinearProdSubdivision α d).h s) = 1) ∧
      (∀ (j : Fin k) (r : ℕ), r ≤ d j →
        (viroLinearProd α d).coeff ((viroLinearProdSubdivision α d).p j.castSucc + r,
          (viroLinearProdSubdivision α d).h j.castSucc + (r : ℝ) * α j) =
            ((d j).choose r : ℝ)) := by
  classical
  induction k with
  | zero =>
    have h1 : ∀ s : Fin 1, (viroLinearProd α d).coeff ((viroLinearProdSubdivision α d).p s,
        (viroLinearProdSubdivision α d).h s) = 1 := fun s ↦ by
      have : s = 0 := Fin.ext (by omega); subst this
      rw [viroLinearProd_zero, viroLinearProdSubdivision_p_zero, viroLinearProdSubdivision_h_zero]
      change (AddMonoidAlgebra.single ((0 : ℕ), (0 : ℝ)) (1 : ℝ)).coeff (0, 0) = 1; simp
    refine ⟨ViroSubdivision.isLowerHull_of_edgeHeight_le (isConvex_viroLinearProdSubdivision hα hd)
      (fun pq hpq ↦ by
        rw [viroLinearProd_zero] at hpq
        have h0 := Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hpq)
        subst h0; simp)
      (fun q hq ↦ by
        rw [viroLinearProd_zero] at hq
        have h0 := Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hq)
        have hq0 : q = 0 := (Prod.mk.inj h0).2
        simp [hq0])
      (fun j ↦ j.elim0) (fun s ↦ by rw [Finsupp.mem_support_iff, h1 s]; exact one_ne_zero),
      h1, fun j ↦ j.elim0⟩
  | succ k ih =>
    let α' : Fin k → ℝ := fun j ↦ α j.castSucc
    let d' : Fin k → ℕ := fun j ↦ d j.castSucc
    let S := viroLinearProdSubdivision α d
    let S' := viroLinearProdSubdivision α' d'
    obtain ⟨hLH', hVert', hBin'⟩ := ih (fun a b hab ↦ hα (Fin.castSucc_lt_castSucc_iff.mpr hab))
      (fun j ↦ hd j.castSucc)
    have hα_top : ∀ j : Fin k, α' j < α (Fin.last k) := fun j ↦ hα (Fin.castSucc_lt_last j)
    have htop : ∀ {pq₁ : ℕ × ℝ}, pq₁ ∈ (viroLinearProd α' d').coeff.support →
        S'.h (Fin.last k) + α (Fin.last k) * ((pq₁.1 : ℝ) - (S'.p (Fin.last k) : ℝ)) ≤ pq₁.2 ∧
          (pq₁.2 = S'.h (Fin.last k) + α (Fin.last k) * ((pq₁.1 : ℝ) - (S'.p (Fin.last k) : ℝ)) →
            pq₁.1 = S'.p (Fin.last k)) := fun hpq₁ ↦
      viroLinearProd_top_line_le (fun j ↦ hd j.castSucc) hα_top hLH' hpq₁
    have hcoeff_edge : ∀ (j : Fin (k + 1)) (r : ℕ), r ≤ d j →
        (viroLinearProd α d).coeff (S.p j.castSucc + r, S.h j.castSucc + (r : ℝ) * α j) =
          ((d j).choose r : ℝ) := fun j r hr ↦ by
      rw [viroLinearProd_succ]
      refine Fin.lastCases (fun hr ↦ ?_) (fun j₀ hr ↦ ?_) j hr
      · rw [show S.p (Fin.last k).castSucc = S'.p (Fin.last k) from
            viroLinearProdSubdivision_p_castSucc α d (Fin.last k),
          show S.h (Fin.last k).castSucc = S'.h (Fin.last k) from
            viroLinearProdSubdivision_h_castSucc α d (Fin.last k),
          coeff_mul_unique_pair (f := viroLinearProd α' d')
            (g := viroLinearFactor (α (Fin.last k)) ^ d (Fin.last k))
            (pq₁ := (S'.p (Fin.last k), S'.h (Fin.last k)))
            (pq₂ := (r, (r : ℝ) * α (Fin.last k)))
            (pq := (S'.p (Fin.last k) + r, S'.h (Fin.last k) + (r : ℝ) * α (Fin.last k))) rfl
            fun a ha b hb hab ↦ by
              obtain ⟨_, hb_q⟩ := mem_support_viroLinearFactor_pow_iff.mp hb
              obtain ⟨hsum_p, hsum_q⟩ := Prod.mk.inj hab
              have hrel : (a.1 : ℝ) - (S'.p (Fin.last k) : ℝ) = (r : ℝ) - (b.1 : ℝ) := by
                have : (a.1 : ℝ) + (b.1 : ℝ) = (S'.p (Fin.last k) : ℝ) + (r : ℝ) := by
                  exact_mod_cast hsum_p
                linarith
              have ha_line : a.2 = S'.h (Fin.last k) +
                  α (Fin.last k) * ((a.1 : ℝ) - (S'.p (Fin.last k) : ℝ)) := by
                linarith [show α (Fin.last k) * ((a.1 : ℝ) - (S'.p (Fin.last k) : ℝ)) =
                  (r : ℝ) * α (Fin.last k) - b.2 by rw [hrel, hb_q]; ring]
              have ha1 : a.1 = S'.p (Fin.last k) := (htop ha).2 ha_line
              have hb1 : b.1 = r := by omega
              exact ⟨Prod.ext ha1 (by rw [ha_line, ha1, sub_self, mul_zero, add_zero]),
                Prod.ext hb1 (by rw [hb_q, hb1])⟩,
          hVert' (Fin.last k), one_mul, coeff_viroLinearFactor_pow]; simp [hr]
      · rw [show S.p j₀.castSucc.castSucc = S'.p j₀.castSucc from
            viroLinearProdSubdivision_p_castSucc α d j₀.castSucc,
          show S.h j₀.castSucc.castSucc = S'.h j₀.castSucc from
            viroLinearProdSubdivision_h_castSucc α d j₀.castSucc,
          coeff_mul_unique_pair (f := viroLinearProd α' d')
            (g := viroLinearFactor (α (Fin.last k)) ^ d (Fin.last k))
            (pq₁ := (S'.p j₀.castSucc + r, S'.h j₀.castSucc + (r : ℝ) * α' j₀))
            (pq₂ := (0, 0))
            (pq := (S'.p j₀.castSucc + r, S'.h j₀.castSucc + (r : ℝ) * α j₀.castSucc))
            (Prod.ext (add_zero _) (by dsimp [α']; ring)) fun a ha b hb hab ↦ by
              obtain ⟨_, hb_q⟩ := mem_support_viroLinearFactor_pow_iff.mp hb
              obtain ⟨hsum_p, hsum_q⟩ := Prod.mk.inj hab
              have hedge := (hLH'.2.2.2.1 j₀ a ha).1
              rw [ViroSubdivision.edgeHeight_eq_sub_castSucc,
                viroLinearProdSubdivision_slope α' (fun j ↦ hd j.castSucc) j₀] at hedge
              have hrel : (a.1 : ℝ) - (S'.p j₀.castSucc : ℝ) = (r : ℝ) - (b.1 : ℝ) := by
                have : (a.1 : ℝ) + (b.1 : ℝ) = (S'.p j₀.castSucc : ℝ) + (r : ℝ) := by
                  exact_mod_cast hsum_p
                linarith
              have hb1 : b.1 = 0 := by_contra fun hb_ne ↦ by
                have : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb_ne)
                have hlt := hα_top j₀; rw [hrel] at hedge; dsimp [α'] at hedge hlt; nlinarith
              have ha1 : a.1 = S'.p j₀.castSucc + r := by omega
              exact ⟨Prod.ext ha1 (by
                  rw [hb_q, hb1, Nat.cast_zero, zero_mul] at hsum_q; dsimp [α']; linarith),
                Prod.ext hb1 (by rw [hb_q, hb1, Nat.cast_zero, zero_mul])⟩,
          hBin' j₀ r hr, coeff_viroLinearFactor_pow]; simp
    have hVert : ∀ s : Fin (k + 2), (viroLinearProd α d).coeff (S.p s, S.h s) = 1 := fun s ↦ by
      refine Fin.lastCases ?_ (fun s₀ ↦ ?_) s
      · have h := hcoeff_edge (Fin.last k) (d (Fin.last k)) le_rfl
        rw [show S.p (Fin.last k).castSucc + d (Fin.last k) = S.p (Fin.last (k + 1)) from
            (viroLinearProdSubdivision_p_succ α d (Fin.last k)).symm,
          show S.h (Fin.last k).castSucc + (d (Fin.last k) : ℝ) * α (Fin.last k) =
            S.h (Fin.last (k + 1)) from
            (viroLinearProdSubdivision_h_succ α d (Fin.last k)).symm,
          Nat.choose_self, Nat.cast_one] at h
        exact h
      · rcases Fin.eq_zero_or_eq_succ s₀ with rfl | ⟨j₀, rfl⟩
        · simpa [show (0 : Fin (k + 1)).castSucc = 0 from rfl] using
            hcoeff_edge 0 0 (Nat.zero_le _)
        · have h := hcoeff_edge j₀.castSucc (d j₀.castSucc) le_rfl
          rwa [← viroLinearProdSubdivision_p_succ, ← viroLinearProdSubdivision_h_succ,
            ← Fin.castSucc_succ j₀, Nat.choose_self, Nat.cast_one] at h
    refine ⟨ViroSubdivision.isLowerHull_of_pos (Nat.succ_pos k)
      (isConvex_viroLinearProdSubdivision hα hd) ?_ ?_
      (fun s ↦ by rw [Finsupp.mem_support_iff, hVert s]; exact one_ne_zero), hVert, hcoeff_edge⟩
    · intro pq hpq; rw [viroLinearProd_succ] at hpq
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hpq)
      have hlast : S.p (Fin.last (k + 1)) = S'.p (Fin.last k) + d (Fin.last k) := by
        rw [show (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ from rfl,
          show S.p (Fin.last k).succ = S.p (Fin.last k).castSucc + d (Fin.last k) from
            viroLinearProdSubdivision_p_succ α d (Fin.last k),
          show S.p (Fin.last k).castSucc = S'.p (Fin.last k) from
            viroLinearProdSubdivision_p_castSucc α d (Fin.last k)]
      rw [viroLinearProdSubdivision_p_zero, hlast]
      exact ⟨Nat.zero_le _, add_le_add (hLH'.2.1 a ha).2
        (mem_support_viroLinearFactor_pow_iff.mp hb).1⟩
    · intro j pq hpq; rw [viroLinearProd_succ] at hpq
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hpq)
      have hb_q := (mem_support_viroLinearFactor_pow_iff.mp hb).2
      rw [ViroSubdivision.edgeHeight_eq_sub_castSucc, viroLinearProdSubdivision_slope α hd j]
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · rw [show S.p (Fin.last k).castSucc = S'.p (Fin.last k) from
            viroLinearProdSubdivision_p_castSucc α d (Fin.last k),
          show S.h (Fin.last k).castSucc = S'.h (Fin.last k) from
            viroLinearProdSubdivision_h_castSucc α d (Fin.last k)]
        have := (htop ha).1
        change S'.h (Fin.last k) + α (Fin.last k) *
          (((a.1 + b.1 : ℕ) : ℝ) - (S'.p (Fin.last k) : ℝ)) ≤ a.2 + b.2
        push_cast; rw [hb_q]; linarith
      · rw [show S.p j₀.castSucc.castSucc = S'.p j₀.castSucc from
            viroLinearProdSubdivision_p_castSucc α d j₀.castSucc,
          show S.h j₀.castSucc.castSucc = S'.h j₀.castSucc from
            viroLinearProdSubdivision_h_castSucc α d j₀.castSucc]
        have hedge := (hLH'.2.2.2.1 j₀ a ha).1
        rw [ViroSubdivision.edgeHeight_eq_sub_castSucc,
          viroLinearProdSubdivision_slope α' (fun j ↦ hd j.castSucc) j₀] at hedge
        have hlt := hα_top j₀
        change S'.h j₀.castSucc + α j₀.castSucc *
          (((a.1 + b.1 : ℕ) : ℝ) - (S'.p j₀.castSucc : ℝ)) ≤ a.2 + b.2
        push_cast; rw [hb_q]; dsimp [α'] at hedge hlt
        nlinarith [Nat.cast_nonneg (α := ℝ) b.1]

/-- Shifted product-of-linear-factors lower hull: multiplying `viroLinearProd α d` by a nonzero
monomial `c * t^{h₀} X^{p₀}` shifts its lower convex hull subdivision by `(p₀, h₀)` and scales
all vertex coefficients by `c`. -/
theorem isLowerHull_single_mul_viroLinearProd {k : ℕ} {α : Fin k → ℝ} (hα : StrictMono α)
    {d : Fin k → ℕ} (hd : ∀ j, 0 < d j) (p₀ : ℕ) {h₀ c : ℝ} (hc : c ≠ 0) :
    ((viroLinearProdSubdivision α d).shift p₀ h₀).IsLowerHull
      (AddMonoidAlgebra.single (p₀, h₀) c * viroLinearProd α d) ∧
      (∀ s : Fin (k + 1),
        (AddMonoidAlgebra.single (p₀, h₀) c * viroLinearProd α d).coeff
          (((viroLinearProdSubdivision α d).shift p₀ h₀).p s,
            ((viroLinearProdSubdivision α d).shift p₀ h₀).h s) = c) := by
  classical
  obtain ⟨hLH, hVert, _⟩ := isLowerHull_viroLinearProd hα hd
  have hsingle : ∀ {a : ℕ × ℝ}, a ∈ (AddMonoidAlgebra.single (p₀, h₀) c).coeff.support →
      a = (p₀, h₀) := fun {a} ha ↦ by_contra fun hne ↦ by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at ha
    exact ha (ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim)
  have hcoeff_shift : ∀ (p : ℕ) (q : ℝ),
      (AddMonoidAlgebra.single (p₀, h₀) c * viroLinearProd α d).coeff (p₀ + p, h₀ + q) =
        c * (viroLinearProd α d).coeff (p, q) := fun p q ↦ by
    simpa using coeff_mul_unique_pair (f := AddMonoidAlgebra.single (p₀, h₀) c)
      (g := viroLinearProd α d) (pq₁ := (p₀, h₀)) (pq₂ := (p, q)) (pq := (p₀ + p, h₀ + q)) rfl
      fun a ha b _ hab ↦ by
        have := hsingle ha; subst this; obtain ⟨hp, hq⟩ := Prod.mk.inj hab
        exact ⟨rfl, Prod.ext (by dsimp at hp; omega) (by dsimp at hq; linarith)⟩
  have hmem_shift :
      ∀ pq ∈ (AddMonoidAlgebra.single (p₀, h₀) c * viroLinearProd α d).coeff.support,
        ∃ b ∈ (viroLinearProd α d).coeff.support, pq = (p₀ + b.1, h₀ + b.2) := fun pq hpq ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hpq)
    rw [hsingle ha]; exact ⟨b, hb, rfl⟩
  have hconv : ((viroLinearProdSubdivision α d).shift p₀ h₀).IsConvex :=
    ⟨fun a b hab ↦ Nat.add_lt_add_left (hLH.1.1 hab) p₀, fun a b hab ↦ by
      rw [ViroSubdivision.shift_slope, ViroSubdivision.shift_slope]; exact hLH.1.2 hab⟩
  refine ⟨ViroSubdivision.isLowerHull_of_edgeHeight_le hconv
    (fun pq hpq ↦ let ⟨b, hb, h⟩ := hmem_shift pq hpq; h ▸
      ⟨Nat.add_le_add_left (hLH.2.1 b hb).1 p₀, Nat.add_le_add_left (hLH.2.1 b hb).2 p₀⟩)
    (fun q hq ↦ by
      obtain ⟨b, hb, heq⟩ := hmem_shift _ hq; obtain ⟨hp, hq'⟩ := Prod.mk.inj heq
      have hb1 : b.1 = (viroLinearProdSubdivision α d).p 0 := by
        simp only [ViroSubdivision.shift_p] at hp; omega
      have hb_mem : ((viroLinearProdSubdivision α d).p 0, b.2) ∈
          (viroLinearProd α d).coeff.support := by
        have hbeq : ((viroLinearProdSubdivision α d).p 0, b.2) = b := Prod.ext hb1.symm rfl
        rwa [hbeq]
      rw [ViroSubdivision.shift_h, hq']
      exact add_le_add_right (hLH.2.2.1 b.2 hb_mem) h₀)
    (fun i pq hpq ↦ by
      obtain ⟨b, hb, rfl⟩ := hmem_shift pq hpq; dsimp only
      rw [Nat.cast_add, ViroSubdivision.shift_edgeHeight]
      exact add_le_add_right (hLH.2.2.2.1 i b hb).1 h₀)
    (fun s ↦ by
      rw [Finsupp.mem_support_iff, ViroSubdivision.shift_p, ViroSubdivision.shift_h,
        hcoeff_shift, hVert s, mul_one]; exact hc),
    fun s ↦ by
      rw [ViroSubdivision.shift_p, ViroSubdivision.shift_h, hcoeff_shift, hVert s, mul_one]⟩

end LinearFactorProducts

/-! ### 2. Nontrivial Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: a strictly convex 2-edge `ViroSubdivision 2` with
`(p, h) = (0, 0), (1, 0), (2, 1)` satisfies `IsConvex`, `IsLowerHull`, and
`HasOppositeSignBinomialFacials` on `1 - X + t X^2`. -/
theorem exists_isLowerHull_and_hasOppositeSignBinomialFacials :
    ∃ (l : ℕ) (_ : Nontrivial (Fin l)) (S : ViroSubdivision l) (f : ViroFamily),
      S.IsConvex ∧ S.IsLowerHull f ∧ S.HasOppositeSignBinomialFacials f := by
  let S : ViroSubdivision 2 := ⟨![0, 1, 2], ![0, 0, 1]⟩
  let f : ViroFamily := AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) (-1) +
    AddMonoidAlgebra.single (2, 1) 1
  have h0 : S.slope 0 = 0 := by rw [ViroSubdivision.slope_def]; simp [S]
  have h1 : S.slope 1 = 1 := by rw [ViroSubdivision.slope_def]; simp [S]; norm_num
  have hconv : S.IsConvex :=
    ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> decide,
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp [h0, h1]⟩
  have hsupp : ∀ pq ∈ f.coeff.support, pq = (0, 0) ∨ pq = (1, 0) ∨ pq = (2, 1) := fun pq hpq ↦
    by_contra fun h ↦ by
      push Not at h; apply Finsupp.mem_support_iff.mp hpq
      simp only [f, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (Ne.symm h.1), ite_eq_right (Ne.symm h.2.1), ite_eq_right (Ne.symm h.2.2)]
      ring
  have hf0 : f.coeff (0, 0) = 1 := by simp [f]
  have hf1 : f.coeff (1, 0) = -1 := by simp [f]
  have hf2 : f.coeff (2, 1) = 1 := by simp [f]
  have hLH : S.IsLowerHull f := ViroSubdivision.isLowerHull_of_pos (by omega : 0 < 2) hconv
    (fun pq hpq ↦ by rcases hsupp pq hpq with rfl | rfl | rfl <;> simp [S])
    (fun i pq hpq ↦ by
      rw [ViroSubdivision.edgeHeight_eq_sub_castSucc]; fin_cases i
      · rcases hsupp pq hpq with rfl | rfl | rfl <;> simp [h0, S]
      · rcases hsupp pq hpq with rfl | rfl | rfl
        · simp [h1, S]
        · simp [h1, S]
        · simp [h1, S]; norm_num)
    (fun k ↦ by
      rw [Finsupp.mem_support_iff]; fin_cases k
      · change f.coeff (0, 0) ≠ 0; rw [hf0]; norm_num
      · change f.coeff (1, 0) ≠ 0; rw [hf1]; norm_num
      · change f.coeff (2, 1) ≠ 0; rw [hf2]; norm_num)
  have hOpp : S.HasOppositeSignBinomialFacials f :=
    ⟨fun i ↦ by
      ext m
      rw [ViroSubdivision.coeff_facialPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X_pow]
      fin_cases i
      · simp only [Fin.mk_zero]
        rw [show S.edgeHeight 0 (m : ℝ) = 0 by
          rw [ViroSubdivision.edgeHeight_eq_sub_castSucc, h0]; simp [S]]
        rcases eq_or_ne m 0 with rfl | h0'
        · simp [S]
        · rcases eq_or_ne m 1 with rfl | h1'
          · simp [S]
          · simp [S, show ¬ m ≤ 1 by omega, h0', h1']
      · simp only [Fin.mk_one]
        rw [show S.edgeHeight 1 (m : ℝ) = (m : ℝ) - 1 by
          rw [ViroSubdivision.edgeHeight_eq_sub_castSucc, h1]; simp [S]]
        rcases eq_or_ne m 1 with rfl | h1'
        · simp [S]
        · rcases eq_or_ne m 2 with rfl | h2'
          · simp [S]; norm_num
          · simp [S, show ¬ (1 ≤ m ∧ m ≤ 2) by omega, h1', h2'],
    fun i ↦ by
      fin_cases i
      · change f.coeff (0, 0) * f.coeff (1, 0) < 0; rw [hf0, hf1]; norm_num
      · change f.coeff (1, 0) * f.coeff (2, 1) < 0; rw [hf1, hf2]; norm_num⟩
  exact ⟨2, inferInstance, S, f, hconv, hLH, hOpp⟩

/-- Negative witness on `Fin 2`: a non-convex subdivision `(0, 0), (1, 1), (2, 0)` fails
`IsConvex`, `IsLowerHull`, and `HasOppositeSignBinomialFacials` on `1 + t X + X^2`. -/
theorem exists_not_isConvex_and_not_hasOppositeSignBinomialFacials :
    ∃ (l : ℕ) (_ : Nontrivial (Fin l)) (S : ViroSubdivision l) (f : ViroFamily),
      ¬ S.IsConvex ∧ ¬ S.IsLowerHull f ∧ ¬ S.HasOppositeSignBinomialFacials f := by
  let S : ViroSubdivision 2 := ⟨![0, 1, 2], ![0, 1, 0]⟩
  let f : ViroFamily := AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 1) 1 +
    AddMonoidAlgebra.single (2, 0) 1
  have hnc : ¬ S.IsConvex := fun hc ↦ by
    have := hc.2 (show (0 : Fin 2) < 1 by decide)
    have : S.slope 0 = 1 := by rw [ViroSubdivision.slope_def]; simp [S]
    have : S.slope 1 = -1 := by rw [ViroSubdivision.slope_def]; simp [S]; norm_num
    linarith
  have hno : ¬ S.HasOppositeSignBinomialFacials f := fun ho ↦ by
    have h0 := ho.2 0; change f.coeff (0, 0) * f.coeff (1, 1) < 0 at h0
    have : f.coeff (0, 0) = 1 := by simp [f]
    have : f.coeff (1, 1) = 1 := by simp [f]
    nlinarith
  exact ⟨2, inferInstance, S, f, hnc, fun h ↦ hnc h.1, hno⟩

end Witnesses

end AlgebraicGeometry
