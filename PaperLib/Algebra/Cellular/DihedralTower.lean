module

public import PaperLib.Algebra.Cellular.DihedralPrimePower
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Minpoly.Field

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Chebyshev Traces, Reduced Cyclic Quotients, and Quadratic `2 × 2` Cellular Towers

Reusable polynomial-splitting, Chinese-remainder, and `2 × 2` nilpotent cellular-tower
infrastructure supporting the converse splitting theorem for finite dihedral group algebras over
arbitrary fields.

## Main declarations

* `DihedralGroup.dihedralTrace`: the central inversion-invariant trace element
  `single (r 1) 1 + single (r (-1)) 1` in `MonoidAlgebra K (DihedralGroup n)`.
* `DihedralGroup.dihedralTrace_mul_comm`, `DihedralGroup.unop_invOpEquiv_dihedralTrace`,
  `DihedralGroup.chebyshevTracePoly`, `DihedralGroup.aeval_chebyshevTracePoly`,
  `DihedralGroup.minpoly_aeval_splits`: centrality, inversion invariance, Chebyshev trace
  polynomials, and polynomial minimal-polynomial splitting preservation.
* `DihedralGroup.isCellularWith_of_nilpotent_twoByTwo_tower`: cellularity of an algebra `B` of
  dimension `≤ 4 d` generated over a central nilpotent element `w` (`w ^ d = 0`,
  `w ^ (d - 1) ≠ 0`) by a `2 × 2` rank-one Gram family `c s t`.
* `DihedralGroup.isCellularWith_of_charTwo_quadratic_tower`,
  `DihedralGroup.isCellularWith_of_charNeTwo_quadratic_tower`: specialization of the `2 × 2`
  nilpotent tower to non-degenerate dihedral quadratic corner algebras in characteristic `2`
  (`λ ≠ 0`) and characteristic `≠ 2` (`λ ^ 2 - 4 ≠ 0`).
* `DihedralGroup.zmod_crt_bijective`, `DihedralGroup.mul_ne_zero_of_crt_rotations`: coprime
  Chinese-remainder rotation bijection and nonvanishing product lemma.
-/

public section

open Module Submodule MulOpposite Polynomial TauCeti CellularAlgebra

namespace DihedralGroup

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- The canonical central trace element `r 1 + r (-1)` in `MonoidAlgebra K (DihedralGroup n)`. -/
@[expose]
noncomputable def dihedralTrace (K : Type*) [CommSemiring K] (n : ℕ) :
    MonoidAlgebra K (DihedralGroup n) :=
  MonoidAlgebra.single (r (1 : ZMod n)) 1 + MonoidAlgebra.single (r (-1 : ZMod n)) 1

/-- Explicit formula for `dihedralTrace K n`. -/
theorem dihedralTrace_def (K : Type*) [CommSemiring K] (n : ℕ) :
    dihedralTrace K n =
      MonoidAlgebra.single (r (1 : ZMod n)) 1 + MonoidAlgebra.single (r (-1 : ZMod n)) 1 :=
  rfl

/-- `dihedralTrace K n` is central in `MonoidAlgebra K (DihedralGroup n)` for every `n ≥ 1`. -/
theorem dihedralTrace_mul_comm (K : Type*) [CommRing K] (n : ℕ) [NeZero n]
    (b : MonoidAlgebra K (DihedralGroup n)) :
    dihedralTrace K n * b = b * dihedralTrace K n := by
  let A := MonoidAlgebra K (DihedralGroup n)
  let r₁ : A := MonoidAlgebra.single (r (1 : ZMod n)) 1
  let s₀ : A := MonoidAlgebra.single (sr (0 : ZMod n)) 1
  have hr₁_z : dihedralTrace K n * r₁ = r₁ * dihedralTrace K n := by
    change (MonoidAlgebra.single (r 1) (1 : K) + MonoidAlgebra.single (r (-1)) 1) *
        MonoidAlgebra.single (r 1) 1 =
      MonoidAlgebra.single (r 1) 1 *
        (MonoidAlgebra.single (r 1) 1 + MonoidAlgebra.single (r (-1)) 1)
    rw [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, r_mul_r, r_mul_r, r_mul_r, neg_add_cancel, add_neg_cancel]
  have hs₀_z : dihedralTrace K n * s₀ = s₀ * dihedralTrace K n := by
    change (MonoidAlgebra.single (r 1) (1 : K) + MonoidAlgebra.single (r (-1)) 1) *
        MonoidAlgebra.single (sr 0) 1 =
      MonoidAlgebra.single (sr 0) 1 *
        (MonoidAlgebra.single (r 1) 1 + MonoidAlgebra.single (r (-1)) 1)
    rw [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, r_mul_sr, r_mul_sr,
      sr_mul_r, sr_mul_r, zero_sub, sub_neg_eq_add, zero_add, zero_add, add_comm]
  have htop : Algebra.adjoin K ({s₀, r₁} : Set A) = ⊤ := adjoin_sr_r_eq_top K n
  have hb_top : b ∈ (⊤ : Subalgebra K A) := trivial
  rw [← htop] at hb_top
  refine Algebra.adjoin_induction (fun g hg ↦ ?_)
    (fun k ↦ by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
    (fun a₁ a₂ _ _ h1 h2 ↦ by
      rw [mul_add (dihedralTrace K n) a₁ a₂, add_mul a₁ a₂ (dihedralTrace K n), h1, h2])
    (fun a₁ a₂ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]) hb_top
  rcases hg with rfl | rfl
  · exact hs₀_z
  · exact hr₁_z

/-- `dihedralTrace K n` is fixed by the canonical group-inversion anti-involution. -/
theorem unop_invOpEquiv_dihedralTrace (K : Type*) [CommSemiring K] (n : ℕ) :
    (PaperLib.MonoidAlgebra.invOpEquiv K (DihedralGroup n) (dihedralTrace K n)).unop =
      dihedralTrace K n := by
  rw [dihedralTrace_def, map_add, MulOpposite.unop_add,
    PaperLib.MonoidAlgebra.unop_invOpEquiv_single, PaperLib.MonoidAlgebra.unop_invOpEquiv_single,
    inv_r, inv_r, neg_neg, add_comm]

/-! ### 1. Polynomial Splitting, Chebyshev Traces, and Reduced Cyclic Quotients -/

/-- Recursive Dickson/Chebyshev polynomial `P_k(X)` satisfying `P_k(u + u⁻¹) = u^k + u⁻ᵏ`. -/
noncomputable def chebyshevTracePoly (K : Type*) [CommRing K] : ℕ → K[X]
  | 0 => C 2
  | 1 => X
  | k + 2 => X * chebyshevTracePoly K (k + 1) - chebyshevTracePoly K k

/-- Evaluating `chebyshevTracePoly K k` at `u + v` for inverse elements `u * v = 1 = v * u` yields
`u ^ k + v ^ k`. -/
theorem aeval_chebyshevTracePoly {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {u v : A} (huv : u * v = 1) (hvu : v * u = 1) :
    ∀ k : ℕ, Polynomial.aeval (u + v) (chebyshevTracePoly K k) = u ^ k + v ^ k
  | 0 => by
    simp only [chebyshevTracePoly, Polynomial.aeval_C, pow_zero, Algebra.algebraMap_eq_smul_one,
      two_smul]
  | 1 => by simp [chebyshevTracePoly]
  | k + 2 => by
    have huvk : u * v ^ (k + 1) = v ^ k := by
      rw [pow_succ', ← mul_assoc, huv, one_mul]
    have hvuk : v * u ^ (k + 1) = u ^ k := by
      rw [pow_succ', ← mul_assoc, hvu, one_mul]
    simp only [chebyshevTracePoly, map_sub, map_mul, Polynomial.aeval_X,
      aeval_chebyshevTracePoly huv hvu (k + 1), aeval_chebyshevTracePoly huv hvu k]
    rw [add_mul, mul_add, mul_add, ← pow_succ', huvk, hvuk, ← pow_succ']
    abel

private theorem multiset_prod_X_sub_C_ne_zero {K : Type*} [Field K] (M : Multiset K) :
    (M.map fun a ↦ X - C a).prod ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) ih

private theorem multiset_prod_splits_X_sub_C {K : Type*} [Field K] (M : Multiset K) :
    (M.map fun a ↦ X - C a).prod.Splits := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.Splits.X_sub_C a).mul ih

private theorem multiset_prod_X_sub_C_dvd_comp {K : Type*} [Field K] (P : K[X]) (M : Multiset K) :
    (M.map fun a ↦ X - C a).prod ∣ (M.map fun a ↦ P - C (P.eval a)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr (by simp)) ih

private theorem multiset_comp_X_sub_C {K : Type*} [Field K] (P : K[X]) (M : Multiset K) :
    ((M.map fun a ↦ X - C (P.eval a)).prod).comp P =
      (M.map fun a ↦ P - C (P.eval a)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, ih, Multiset.map_cons, Multiset.prod_cons]

/-- If `minpoly K z` splits over `K`, then `minpoly K (aeval z P)` splits over `K` for every
polynomial `P : K[X]`. -/
theorem minpoly_aeval_splits {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {z : A} (hz : (minpoly K z).Splits) (P : K[X]) :
    (minpoly K (Polynomial.aeval z P)).Splits := by
  let μ := minpoly K z
  have hmonic : μ.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  have hμ_eq : μ = (μ.roots.map fun a ↦ X - C a).prod := by
    have h := hz.eq_prod_roots
    rwa [hmonic.leadingCoeff, map_one, one_mul] at h
  let M' : Multiset K := μ.roots.map P.eval
  let Q : K[X] := (M'.map fun b ↦ X - C b).prod
  have hQ_eq : Q = (μ.roots.map fun a ↦ X - C (P.eval a)).prod := by
    dsimp only [Q, M']
    rw [Multiset.map_map]
    rfl
  have hQ_ne : Q ≠ 0 := multiset_prod_X_sub_C_ne_zero M'
  have hQ_sp : Q.Splits := multiset_prod_splits_X_sub_C M'
  have hdvd : μ ∣ Q.comp P := by
    rw [hμ_eq, hQ_eq, multiset_comp_X_sub_C]
    exact multiset_prod_X_sub_C_dvd_comp P μ.roots
  obtain ⟨R, hR⟩ := hdvd
  have haeval : Polynomial.aeval (Polynomial.aeval z P) Q = 0 := by
    rw [← Polynomial.aeval_comp, hR, map_mul, minpoly.aeval, zero_mul]
  exact hQ_sp.of_dvd hQ_ne (minpoly.dvd K _ haeval)

/-- In any `K`-algebra `A`, if `g ^ m = 1` with `(m : K) ≠ 0`, then `K[g]` is reduced:
`(aeval g P) ^ 2 = 0` implies `aeval g P = 0`. -/
theorem aeval_eq_zero_of_sq_eq_zero_of_pow_eq_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {g : A} {m : ℕ} (hm0 : m ≠ 0) (hmK : (m : K) ≠ 0) (hg : g ^ m = 1)
    {P : K[X]} (hP2 : Polynomial.aeval g P * Polynomial.aeval g P = 0) :
    Polynomial.aeval g P = 0 := by
  have hXm_ne : (X ^ m - 1 : K[X]) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm0) 1
  have hirr_dvd_mul {q a b : K[X]} (hq : Irreducible q) (hdvd : q ∣ a * b) (hna : ¬ (q ∣ a)) :
      q ∣ b :=
    (hq.coprime_iff_not_dvd.mpr hna).dvd_of_dvd_mul_left hdvd
  have hirr_dvd_sq {q a : K[X]} (hq : Irreducible q) (h : q ∣ a ^ 2) : q ∣ a := by
    rw [sq] at h
    by_cases hqa : q ∣ a
    · exact hqa
    · exact hirr_dvd_mul hq h hqa
  have hno_sq : ∀ q : K[X], Irreducible q → ¬ (q ^ 2 ∣ X ^ m - 1) := by
    intro q hq ⟨h, hh⟩
    have hder := congrArg Polynomial.derivative hh
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
      sq] at hder
    have hqdvd : q ∣ C (m : K) * X ^ (m - 1) := by
      refine ⟨(derivative q + derivative q) * h + q * derivative h, ?_⟩
      rw [hder]; ring
    have hq_not_C : ¬ (q ∣ C (m : K)) := fun hc ↦
      hq.not_isUnit (isUnit_of_dvd_unit hc ((IsUnit.mk0 (m : K) hmK).map C))
    have hq_Xm1 : q ∣ X ^ (m - 1) := hirr_dvd_mul hq hqdvd hq_not_C
    have hq_Xm : q ∣ X ^ m := by
      rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0), pow_succ]
      exact dvd_mul_of_dvd_left hq_Xm1 X
    have hq_Xm_sub : q ∣ X ^ m - 1 := ⟨q * h, by rw [hh, sq, mul_assoc]⟩
    have hq_one : q ∣ 1 := by
      simpa using dvd_sub hq_Xm hq_Xm_sub
    exact hq.not_isUnit (isUnit_of_dvd_one hq_one)
  have hdvd_of_sq : ∀ d : ℕ, ∀ f : K[X], f.natDegree ≤ d → f ∣ X ^ m - 1 →
      ∀ Q : K[X], f ∣ Q ^ 2 → f ∣ Q := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hdeg hfXm Q hfQ2
      have hf0 : f ≠ 0 := ne_zero_of_dvd_ne_zero hXm_ne hfXm
      by_cases h0 : f.natDegree = 0
      · have hu : IsUnit f := Polynomial.isUnit_iff_degree_eq_zero.mpr <|
          (Polynomial.degree_eq_natDegree hf0).trans (by simp [h0])
        exact hu.dvd
      · have hnu : ¬ IsUnit f := fun hu ↦ h0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
        obtain ⟨q, hq_irr, f₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
        have hq0 : q ≠ 0 := hq_irr.ne_zero
        have hf₁0 : f₁ ≠ 0 := right_ne_zero_of_mul hf0
        have hq_deg : 0 < q.natDegree := by
          by_contra! hle
          exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr <|
            (Polynomial.degree_eq_natDegree hq0).trans (by simp [Nat.le_zero.mp hle]))
        have hf₁_deg : f₁.natDegree < d := by
          rw [Polynomial.natDegree_mul hq0 hf₁0] at hdeg; omega
        have hqQ : q ∣ Q := hirr_dvd_sq hq_irr ((dvd_mul_right q f₁).trans hfQ2)
        obtain ⟨Q₁, rfl⟩ := hqQ
        have hnot_qf₁ : ¬ (q ∣ f₁) := by
          rintro ⟨t, rfl⟩
          obtain ⟨s, hs⟩ := hfXm
          exact hno_sq q hq_irr ⟨t * s, by rw [hs]; ring⟩
        have hcop : IsCoprime f₁ q :=
          (hq_irr.coprime_iff_not_dvd.mpr hnot_qf₁).symm
        have hf₁_mul : f₁ ∣ q * Q₁ ^ 2 := by
          obtain ⟨w, hw⟩ := hfQ2
          refine ⟨w, mul_left_cancel₀ hq0 ?_⟩
          calc q * (q * Q₁ ^ 2) = (q * Q₁) ^ 2 := by ring
            _ = q * f₁ * w := hw
            _ = q * (f₁ * w) := by ring
        have hf₁_Q₁2 : f₁ ∣ Q₁ ^ 2 := hcop.dvd_of_dvd_mul_left hf₁_mul
        have hf₁_Xm : f₁ ∣ X ^ m - 1 := (dvd_mul_left f₁ q).trans hfXm
        exact mul_dvd_mul_left q (ih f₁.natDegree hf₁_deg f₁ le_rfl hf₁_Xm Q₁ hf₁_Q₁2)
  have hg_alg : IsIntegral K g :=
    ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm0, by simp [hg]⟩
  have hμ_Xm : minpoly K g ∣ X ^ m - 1 := minpoly.dvd K g (by simp [hg])
  have hμ_P2 : minpoly K g ∣ P ^ 2 :=
    minpoly.dvd K g (by rw [sq, map_mul, hP2])
  obtain ⟨R, hR⟩ := hdvd_of_sq (minpoly K g).natDegree (minpoly K g) le_rfl hμ_Xm P hμ_P2
  rw [hR, map_mul, minpoly.aeval, zero_mul]

/-! ### 2. Master `2 × 2` Nilpotent Tower Lemma and Quadratic Corner Specializations -/

/-- Cellularity of a finite-dimensional `K`-algebra `B` of dimension `≤ 4 d` admitting a central
`ι`-fixed nilpotent element `w` (`w ^ d = 0`, `w ^ (d - 1) ≠ 0`) and a `2 × 2` rank-one
multiplicative family `c : Fin 2 → Fin 2 → B` satisfying `(ι (c s t)).unop = c t s`. -/
theorem isCellularWith_of_nilpotent_twoByTwo_tower {K B : Type*} [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (d : ℕ) (ι : B ≃ₐ[K] Bᵐᵒᵖ)
    (hfinrank : Module.finrank K B ≤ 4 * d) (w : B) (c : Fin 2 → Fin 2 → B)
    (φ : Fin 2 → Fin 2 → K)
    (hw_comm : ∀ b : B, w * b = b * w)
    (hw_inv : (ι w).unop = w)
    (hw_pow_d : w ^ d = 0)
    (hw_pow_d1 : w ^ (d - 1) ≠ 0)
    (hc_inv : ∀ s t, (ι (c s t)).unop = c t s)
    (hc_mul : ∀ u v s t, c u v * c s t = φ v s • c u t)
    (hone : (1 : B) ∈ span K (Set.range fun p : Fin 2 × Fin 2 ↦ c p.1 p.2))
    (hφ_row : ∀ s₀ : Fin 2, ∃ (v : Fin 2) (α : K), α ≠ 0 ∧ ∀ s, φ v s = if s = s₀ then α else 0)
    (hφ_col : ∀ t₀ : Fin 2, ∃ (u : Fin 2) (β : K), β ≠ 0 ∧ ∀ t, φ t u = if t = t₀ then β else 0) :
    IsCellularWith K ι := by
  classical
  have hw_pow_comm (k : ℕ) (b : B) : w ^ k * b = b * w ^ k :=
    (Commute.pow_left (hw_comm b) k).eq
  have hι_w_pow (k : ℕ) : (ι (w ^ k)).unop = w ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, MulOpposite.unop_mul, ih, hw_inv, hw_pow_comm k w, ← pow_succ']
  let M : OrderDual (Fin d) → Type := fun _ ↦ Fin 2
  let bFun : (Σ μ : OrderDual (Fin d), M μ × M μ) → B :=
    fun ⟨μ, s, t⟩ ↦ w ^ (OrderDual.ofDual μ).1 * c s t
  have hw_linInd : ∀ f : Fin d → K, (∑ k : Fin d, f k • w ^ k.1) * c 0 0 = 0 →
      ∀ k : Fin d, f k = 0 := by
    intro f hf0
    set zw : B := ∑ k : Fin d, f k • w ^ k.1
    have hzw_comm (b : B) : zw * b = b * zw := by
      dsimp only [zw]
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, hw_pow_comm]
    obtain ⟨v₀, α₀, hα₀, hv₀⟩ := hφ_row 0
    obtain ⟨u₀, β₀, hβ₀, hu₀⟩ := hφ_col 0
    have hkill_c (u t : Fin 2) : zw * c u t = 0 := by
      have hprod : (c u v₀ * (zw * c 0 0)) * c u₀ t = (α₀ * β₀) • (zw * c u t) := by
        rw [← mul_assoc (c u v₀), ← hzw_comm (c u v₀), mul_assoc zw, hc_mul u v₀ 0 0,
          hv₀ 0, ite_eq_left rfl, mul_smul_comm, smul_mul_assoc, mul_assoc,
          hc_mul u 0 u₀ t, hu₀ 0, ite_eq_left rfl, mul_smul_comm, smul_smul]
      rw [hf0, mul_zero, zero_mul] at hprod
      exact smul_eq_zero_iff_right (mul_ne_zero hα₀ hβ₀) |>.mp hprod.symm
    have hzw_one : zw * 1 = 0 := by
      refine span_induction (fun _ hx ↦ ?_) (mul_zero zw)
        (fun _ _ _ _ h1 h2 ↦ by rw [mul_add, h1, h2, add_zero])
        (fun r _ _ h1 ↦ by rw [mul_smul_comm, h1, smul_zero]) hone
      rcases hx with ⟨⟨u, t⟩, rfl⟩
      exact hkill_c u t
    rw [mul_one] at hzw_one
    by_contra! hex
    have hne : (Finset.univ.filter fun k : Fin d ↦ f k ≠ 0).Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := (Finset.univ.filter fun k : Fin d ↦ f k ≠ 0).exists_minimal hne
    have hfk₀ : f k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
    have hmul : w ^ (d - 1 - k₀.1) * zw = f k₀ • w ^ (d - 1) := by
      dsimp only [zw]
      rw [Finset.mul_sum, Finset.sum_eq_single k₀]
      · rw [mul_smul_comm, ← pow_add, show d - 1 - k₀.1 + k₀.1 = d - 1 by omega]
      · intro k _ hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hfk0 : f k = 0 := by
            by_contra hfk
            exact hlt.not_ge (@hk₀_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk⟩) hlt.le)
          rw [hfk0, zero_smul, mul_zero]
        · rw [mul_smul_comm, ← pow_add]
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show d ≤ d - 1 - k₀.1 + k.1 by omega)
          rw [hq, pow_add, hw_pow_d, zero_mul, smul_zero]
      · intro hnk; exact False.elim (hnk (Finset.mem_univ k₀))
    rw [hzw_one, mul_zero] at hmul
    exact hfk₀ (smul_eq_zero_iff_left hw_pow_d1 |>.mp hmul.symm)
  have hb_linInd : LinearIndependent K bFun := by
    rw [Fintype.linearIndependent_iff]
    intro a ha ⟨μ₀, s₀, t₀⟩
    obtain ⟨v_L, α, hα, hv_L⟩ := hφ_row s₀
    obtain ⟨u_R, β, hβ, hu_R⟩ := hφ_col t₀
    have hsum_zero : (∑ k : Fin d, a ⟨OrderDual.toDual k, s₀, t₀⟩ • w ^ k.1) * c 0 0 = 0 := by
      have hmul : c 0 v_L * (∑ idx, a idx • bFun idx) * c u_R 0 =
          (α * β) • ((∑ k : Fin d, a ⟨OrderDual.toDual k, s₀, t₀⟩ • w ^ k.1) * c 0 0) := by
        have hrew : ∑ idx : (Σ μ : OrderDual (Fin d), M μ × M μ), a idx • bFun idx =
            ∑ k : Fin d, ∑ s : Fin 2, ∑ t : Fin 2,
              a ⟨OrderDual.toDual k, s, t⟩ • (w ^ k.1 * c s t) := by
          rw [Fintype.sum_sigma]
          refine Fintype.sum_equiv OrderDual.ofDual _ _ fun μ ↦ ?_
          rw [Fintype.sum_prod_type]
          rfl
        rw [hrew, Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        have hinner (k : Fin d) :
            ∑ s : Fin 2, ∑ t : Fin 2,
              a ⟨OrderDual.toDual k, s, t⟩ • (c 0 v_L * (w ^ k.1 * c s t) * c u_R 0) =
              a ⟨OrderDual.toDual k, s₀, t₀⟩ • ((α * β) • (w ^ k.1 * c 0 0)) := by
          have hst (s t : Fin 2) :
              c 0 v_L * (w ^ k.1 * c s t) * c u_R 0 =
                (if s = s₀ then α else 0) • (if t = t₀ then β else 0) • (w ^ k.1 * c 0 0) := by
            rw [← mul_assoc (c 0 v_L), ← hw_pow_comm k.1 (c 0 v_L), mul_assoc (w ^ k.1),
              hc_mul 0 v_L s t, hv_L s, mul_smul_comm, smul_mul_assoc, mul_assoc (w ^ k.1),
              hc_mul 0 t u_R 0, hu_R t, mul_smul_comm]
          simp_rw [hst]
          rw [Finset.sum_eq_single s₀, Finset.sum_eq_single t₀]
          · simp [smul_smul]
          · intro t _ ht; simp [ht]
          · intro hnt; exact False.elim (hnt (Finset.mem_univ t₀))
          · intro s _ hs
            exact Finset.sum_eq_zero fun t _ ↦ by simp [hs]
          · intro hns; exact False.elim (hns (Finset.mem_univ s₀))
        simp_rw [hinner]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
      rw [ha, mul_zero, zero_mul] at hmul
      exact smul_eq_zero_iff_right (mul_ne_zero hα hβ) |>.mp hmul.symm
    exact hw_linInd (fun k ↦ a ⟨OrderDual.toDual k, s₀, t₀⟩) hsum_zero (OrderDual.ofDual μ₀)
  have hcard : Fintype.card (Σ μ : OrderDual (Fin d), M μ × M μ) = 4 * d := by
    rw [Fintype.card_sigma]
    simp only [M, Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_congr OrderDual.ofDual, smul_eq_mul]
    ring
  have hfinrank_eq : Fintype.card (Σ μ : OrderDual (Fin d), M μ × M μ) = Module.finrank K B := by
    have hle := hb_linInd.fintype_card_le_finrank
    omega
  let bCell : Basis (Σ μ : OrderDual (Fin d), M μ × M μ) K B :=
    basisOfLinearIndependentOfCardEqFinrank' bFun hb_linInd hfinrank_eq
  have hb_apply (idx) : bCell idx = bFun idx :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' bFun hb_linInd hfinrank_eq) idx
  have hw_all (ν : OrderDual (Fin d)) (s : M ν) :
      ∃ r : M ν → K, ∀ t : M ν,
        w * bCell ⟨ν, s, t⟩ - ∑ u : M ν, r u • bCell ⟨ν, u, t⟩ ∈
          span K (bCell '' {i | i.1 < ν}) := by
    refine ⟨0, fun t ↦ ?_⟩
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [hb_apply]; dsimp only [bFun]
    rw [← mul_assoc, ← pow_succ']
    let k := (OrderDual.ofDual ν).1
    by_cases hk : k + 1 < d
    · let ν' : OrderDual (Fin d) := OrderDual.toDual ⟨k + 1, hk⟩
      have hlt : ν' < ν := by
        change k < k + 1; omega
      rw [← show bCell ⟨ν', s, t⟩ = w ^ (k + 1) * c s t from hb_apply _]
      exact subset_span ⟨⟨ν', s, t⟩, hlt, rfl⟩
    · have hkd : k + 1 = d := by have := (OrderDual.ofDual ν).2; omega
      change w ^ (k + 1) * c s t ∈ _
      rw [hkd, hw_pow_d, zero_mul]
      exact zero_mem _
  have hc_all (u₀ v₀ : Fin 2) (ν : OrderDual (Fin d)) (s : M ν) :
      ∃ r : M ν → K, ∀ t : M ν,
        c u₀ v₀ * bCell ⟨ν, s, t⟩ - ∑ u : M ν, r u • bCell ⟨ν, u, t⟩ ∈
          span K (bCell '' {i | i.1 < ν}) := by
    refine ⟨fun u ↦ if u = u₀ then φ v₀ s else 0, fun t ↦ ?_⟩
    have hsum : (∑ u : Fin 2, (if u = u₀ then φ v₀ s else 0) • bCell ⟨ν, u, t⟩) =
        φ v₀ s • bCell ⟨ν, u₀, t⟩ := by
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one u₀ with rfl | rfl <;> simp
    rw [hsum, hb_apply, hb_apply]; dsimp only [bFun]
    rw [← mul_assoc, ← hw_pow_comm _ (c u₀ v₀), mul_assoc, hc_mul, mul_smul_comm, sub_self]
    exact zero_mem _
  let bCellCB : CellularBasis K B M :=
    { basis := bCell
      antiInvolution := ι
      unop_antiInvolution_basis := fun μ s t ↦ by
        rw [hb_apply, hb_apply]; dsimp only [bFun]
        rw [map_mul, MulOpposite.unop_mul, hc_inv, hι_w_pow, ← hw_pow_comm]
      exists_mul_basis := fun a μ s ↦ by
        let S : Set B := {w, c 0 0, c 0 1, c 1 0, c 1 1}
        have htop : Algebra.adjoin K S = ⊤ := by
          rw [eq_top_iff]
          intro b _
          rw [← bCell.sum_repr b]
          refine sum_mem fun ⟨ν, u, v⟩ _ ↦ Subalgebra.smul_mem _ ?_ _
          rw [hb_apply]; dsimp only [bFun]
          have hwS : w ∈ Algebra.adjoin K S := Algebra.subset_adjoin (by simp [S])
          have hcS : c u v ∈ Algebra.adjoin K S := by
            rcases fin2_eq_zero_or_one u with rfl | rfl <;>
              rcases fin2_eq_zero_or_one v with rfl | rfl <;>
              exact Algebra.subset_adjoin (by simp [S])
          exact mul_mem (pow_mem hwS _) hcS
        have ha_mem : a ∈ cellularMulSubalgebra bCell μ := by
          have ha_top : a ∈ (⊤ : Subalgebra K B) := trivial
          rw [← htop] at ha_top
          refine Algebra.adjoin_le ?_ ha_top
          rintro g (rfl | rfl | rfl | rfl | rfl)
          · exact mem_cellularMulSubalgebra_of_forall bCell hw_all μ
          · exact mem_cellularMulSubalgebra_of_forall bCell (hc_all 0 0) μ
          · exact mem_cellularMulSubalgebra_of_forall bCell (hc_all 0 1) μ
          · exact mem_cellularMulSubalgebra_of_forall bCell (hc_all 1 0) μ
          · exact mem_cellularMulSubalgebra_of_forall bCell (hc_all 1 1) μ
        exact exists_mul_basis_of_mem_cellularMulSubalgebra ha_mem s }
  exact IsCellularWith.of_cellularBasis bCellCB

/-- Characteristic-`2` quadratic corner specialization of
`isCellularWith_of_nilpotent_twoByTwo_tower` when `gB + gInvB = lam • 1` with `lam ≠ 0`. -/
theorem isCellularWith_of_charTwo_quadratic_tower {K B : Type*} [Field K] [CharP K 2] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (d : ℕ) (ιB : B ≃ₐ[K] Bᵐᵒᵖ)
    (hfinrank : Module.finrank K B ≤ 4 * d)
    {gB gInvB sB wB : B} {lam : K} (hlam0 : lam ≠ 0)
    (hgB_inv : gB * gInvB = 1) (hgB_add : gB + gInvB = lam • 1)
    (hsB_sq : sB * sB = 1) (hsB_gB : sB * gB = gInvB * sB) (hsB_gInvB : sB * gInvB = gB * sB)
    (hιB_sB : (ιB sB).unop = sB) (hιB_gB : (ιB gB).unop = gInvB)
    (hwB_comm : ∀ b : B, wB * b = b * wB) (hwB_inv : (ιB wB).unop = wB)
    (hwB_pow_d : wB ^ d = 0) (hwB_pow_d1 : wB ^ (d - 1) ≠ 0) :
    IsCellularWith K ιB := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hadd_B (x : B) : x + x = 0 := by rw [← two_smul K x, h2, zero_smul]
  let uB : B := 1 + sB
  have huB_sq : uB * uB = 0 := by
    dsimp only [uB]
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsB_sq]
    calc 1 + sB + (sB + 1) = (1 + 1) + (sB + sB) := by abel
      _ = 0 := by rw [hadd_B 1, hadd_B sB, add_zero]
  have hsB_uB : sB * uB = uB := by
    dsimp only [uB]; rw [mul_add, mul_one, hsB_sq, add_comm]
  have huB_gB_uB : uB * gB * uB = lam • uB := by
    calc (1 + sB) * gB * uB = (gB + sB * gB) * uB := by rw [add_mul, one_mul]
      _ = gB * uB + gInvB * (sB * uB) := by rw [hsB_gB, add_mul, mul_assoc]
      _ = (gB + gInvB) * uB := by rw [hsB_uB, add_mul]
      _ = lam • uB := by rw [hgB_add, smul_mul_assoc, one_mul]
  let e₀ : B := lam⁻¹ • (gB * uB)
  let e₁ : B := 1 + e₀
  let e₀₁ : B := lam⁻¹ • (e₀ * (gB * sB) * e₁)
  let e₁₀ : B := uB
  have he₀_idem : e₀ * e₀ = e₀ := by
    dsimp only [e₀]
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc gB uB (gB * uB), ← mul_assoc uB gB uB,
      huB_gB_uB, mul_smul_comm, smul_smul, smul_smul,
      show lam⁻¹ * lam⁻¹ * lam = lam⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hlam0, mul_one]]
  have he₁_idem : e₁ * e₁ = e₁ := by
    dsimp only [e₁]
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, he₀_idem]
    calc 1 + e₀ + (e₀ + e₀) = 1 + e₀ + 0 := by rw [hadd_B e₀]
      _ = 1 + e₀ := add_zero _
  have he₀_e₁ : e₀ * e₁ = 0 := by
    dsimp only [e₁]; rw [mul_add, mul_one, he₀_idem, hadd_B]
  have he₁_e₀ : e₁ * e₀ = 0 := by
    dsimp only [e₁]; rw [add_mul, one_mul, he₀_idem, hadd_B]
  have hgInvB_eq : gInvB = lam • 1 + gB := by
    calc gInvB = (gB + gB) + gInvB := by rw [hadd_B gB, zero_add]
      _ = gB + (gB + gInvB) := by abel
      _ = lam • 1 + gB := by rw [hgB_add, add_comm]
  have hι_e₀ : (ιB e₀).unop = e₁ := by
    dsimp only [e₀, e₁]
    have huB_inv : (ιB uB).unop = uB := by
      dsimp only [uB]; rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hιB_sB]
    rw [map_smul, MulOpposite.unop_smul, map_mul, MulOpposite.unop_mul, huB_inv, hιB_gB]
    calc lam⁻¹ • ((1 + sB) * gInvB)
        = lam⁻¹ • (gInvB + gB * sB) := by rw [add_mul, one_mul, hsB_gInvB]
      _ = lam⁻¹ • (lam • 1 + gB * uB) := by
          rw [hgInvB_eq]; dsimp only [uB]; rw [mul_add, mul_one, add_assoc]
      _ = 1 + e₀ := by rw [smul_add, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  have hι_e₁ : (ιB e₁).unop = e₀ := by
    dsimp only [e₁]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hι_e₀,
      ← add_assoc, hadd_B 1, zero_add]
  have hι_e₁₀ : (ιB e₁₀).unop = e₁₀ := by
    dsimp only [e₁₀, uB]
    rw [map_add, MulOpposite.unop_add, map_one, MulOpposite.unop_one, hιB_sB]
  have hι_e₀₁ : (ιB e₀₁).unop = e₀₁ := by
    have hgs_inv : (ιB (gB * sB)).unop = gB * sB := by
      rw [map_mul, MulOpposite.unop_mul, hιB_sB, hιB_gB, hsB_gInvB]
    dsimp only [e₀₁]
    rw [map_smul, MulOpposite.unop_smul, map_mul, MulOpposite.unop_mul,
      map_mul, MulOpposite.unop_mul, hι_e₁, hgs_inv, hι_e₀, ← mul_assoc]
  have he₀_e₁₀ : e₀ * e₁₀ = 0 := by
    dsimp only [e₀, e₁₀]; rw [smul_mul_assoc, mul_assoc, huB_sq, mul_zero, smul_zero]
  have he₁_e₁₀ : e₁ * e₁₀ = e₁₀ := by
    dsimp only [e₁]; rw [add_mul, one_mul, he₀_e₁₀, add_zero]
  have he₁₀_e₀ : e₁₀ * e₀ = e₁₀ := by
    dsimp only [e₀, e₁₀]
    rw [mul_smul_comm, ← mul_assoc, huB_gB_uB, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  have he₁₀_e₁ : e₁₀ * e₁ = 0 := by
    dsimp only [e₁]; rw [mul_add, mul_one, he₁₀_e₀, hadd_B]
  have he₀₁_simp : e₀₁ = lam⁻¹ • (e₀ * gB * sB) := by
    have hgs_e₀ : gB * sB * e₀ = lam⁻¹ • uB := by
      dsimp only [e₀]
      rw [mul_smul_comm, mul_assoc gB sB (gB * uB), ← mul_assoc sB gB uB, hsB_gB,
        mul_assoc gInvB sB uB, hsB_uB, ← mul_assoc gB gInvB uB, hgB_inv, one_mul]
    have he₀_gs_e₀ : e₀ * (gB * sB) * e₀ = 0 := by
      rw [mul_assoc e₀ (gB * sB) e₀, hgs_e₀, mul_smul_comm, he₀_e₁₀, smul_zero]
    dsimp only [e₀₁, e₁]
    rw [mul_add, mul_one, he₀_gs_e₀, add_zero, mul_assoc]
  have he₀₁_e₁₀ : e₀₁ * e₁₀ = e₀ := by
    rw [he₀₁_simp]
    dsimp only [e₁₀]
    rw [smul_mul_assoc, mul_assoc (e₀ * gB) sB uB, hsB_uB, mul_assoc e₀ gB uB]
    change lam⁻¹ • (e₀ * (gB * uB)) = e₀
    have hgu : gB * uB = lam • e₀ := by
      dsimp only [e₀]; rw [smul_smul, mul_inv_cancel₀ hlam0, one_smul]
    rw [hgu, mul_smul_comm, he₀_idem, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  have he₁₀_e₀₁ : e₁₀ * e₀₁ = e₁ := by
    rw [he₀₁_simp]
    dsimp only [e₁₀]
    rw [mul_smul_comm, ← mul_assoc uB (e₀ * gB) sB, ← mul_assoc uB e₀ gB, he₁₀_e₀]
    have hubs : uB * gB * sB = lam • e₁ := by
      dsimp only [uB, e₁, e₀]
      rw [add_mul 1 sB gB, one_mul, hsB_gB, add_mul gB (gInvB * sB) sB,
        mul_assoc gInvB sB sB, hsB_sq, mul_one, hgInvB_eq,
        smul_add, smul_smul, mul_inv_cancel₀ hlam0, one_smul, mul_add gB 1 sB, mul_one]
      abel
    rw [hubs, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  let E : Fin 2 → Fin 2 → B
    | 0, 0 => e₀
    | 0, 1 => e₀₁
    | 1, 0 => e₁₀
    | 1, 1 => e₁
  have hE_mul (u v s t : Fin 2) :
      E u v * E s t = (if v = s then (1 : K) else 0) • E u t := by
    have he₀_e₀₁ : e₀ * e₀₁ = e₀₁ := by
      dsimp only [e₀₁]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, he₀_idem]
    have he₁_e₀₁ : e₁ * e₀₁ = 0 := by
      dsimp only [e₀₁]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, he₁_e₀, zero_mul,
        zero_mul, smul_zero]
    have he₀₁_e₁ : e₀₁ * e₁ = e₀₁ := by
      dsimp only [e₀₁]; rw [smul_mul_assoc, mul_assoc, he₁_idem]
    have he₀₁_e₀ : e₀₁ * e₀ = 0 := by
      dsimp only [e₀₁]; rw [smul_mul_assoc, mul_assoc, he₁_e₀, mul_zero, smul_zero]
    have he₀₁_sq : e₀₁ * e₀₁ = 0 := by
      calc e₀₁ * e₀₁ = (e₀₁ * e₁) * e₀₁ := by rw [he₀₁_e₁]
        _ = e₀₁ * (e₁ * e₀₁) := mul_assoc _ _ _
        _ = 0 := by rw [he₁_e₀₁, mul_zero]
    have he₁₀_sq : e₁₀ * e₁₀ = 0 := huB_sq
    rcases fin2_eq_zero_or_one u with rfl | rfl <;>
      rcases fin2_eq_zero_or_one v with rfl | rfl <;>
      rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      rcases fin2_eq_zero_or_one t with rfl | rfl <;>
      simp [E, he₀_idem, he₁_idem, he₀_e₁, he₁_e₀, he₀_e₁₀, he₁_e₁₀, he₁₀_e₀, he₁₀_e₁,
        he₀₁_e₁₀, he₁₀_e₀₁, he₀_e₀₁, he₁_e₀₁, he₀₁_e₁, he₀₁_e₀, he₀₁_sq, he₁₀_sq]
  let cMat : Fin 2 → Fin 2 → B := fun s t ↦ E s (1 - t)
  let φMat : Fin 2 → Fin 2 → K := fun v s ↦ if 1 - v = s then 1 else 0
  have hcMat_inv (s t : Fin 2) : (ιB (cMat s t)).unop = cMat t s := by
    rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      rcases fin2_eq_zero_or_one t with rfl | rfl <;>
      simp [cMat, E, hι_e₀, hι_e₁, hι_e₀₁, hι_e₁₀]
  have hcMat_mul (u v s t : Fin 2) :
      cMat u v * cMat s t = φMat v s • cMat u t := hE_mul u (1 - v) s (1 - t)
  have hone_cMat : (1 : B) ∈ span K (Set.range fun p : Fin 2 × Fin 2 ↦ cMat p.1 p.2) := by
    have h01 : cMat 0 1 = e₀ := by simp [cMat, E]
    have h10 : cMat 1 0 = e₁ := by simp [cMat, E]
    have h1 : (1 : B) = cMat 0 1 + cMat 1 0 := by
      rw [h01, h10]
      dsimp only [e₁]
      rw [← add_assoc, add_comm e₀ 1, add_assoc, hadd_B, add_zero]
    rw [h1]
    exact add_mem (subset_span ⟨(0, 1), rfl⟩) (subset_span ⟨(1, 0), rfl⟩)
  have hφMat_row (s₀' : Fin 2) :
      ∃ (v : Fin 2) (α : K), α ≠ 0 ∧ ∀ s, φMat v s = if s = s₀' then α else 0 := by
    refine ⟨1 - s₀', 1, one_ne_zero, fun s ↦ ?_⟩
    rcases fin2_eq_zero_or_one s₀' with rfl | rfl <;>
      rcases fin2_eq_zero_or_one s with rfl | rfl <;> simp [φMat]
  have hφMat_col (t₀' : Fin 2) :
      ∃ (u : Fin 2) (β : K), β ≠ 0 ∧ ∀ t, φMat t u = if t = t₀' then β else 0 := by
    refine ⟨1 - t₀', 1, one_ne_zero, fun t ↦ ?_⟩
    rcases fin2_eq_zero_or_one t₀' with rfl | rfl <;>
      rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [φMat]
  exact isCellularWith_of_nilpotent_twoByTwo_tower d ιB hfinrank wB cMat φMat
    hwB_comm hwB_inv hwB_pow_d hwB_pow_d1 hcMat_inv hcMat_mul hone_cMat
    hφMat_row hφMat_col

/-- Characteristic-`≠ 2` quadratic corner specialization of
`isCellularWith_of_nilpotent_twoByTwo_tower` when `gB + gInvB = lam • 1` with `lam ^ 2 - 4 ≠ 0`. -/
theorem isCellularWith_of_charNeTwo_quadratic_tower {K B : Type*} [Field K] [Ring B]
    [Algebra K B] [FiniteDimensional K B] (d : ℕ) (ιB : B ≃ₐ[K] Bᵐᵒᵖ)
    (hfinrank : Module.finrank K B ≤ 4 * d) (h2 : (2 : K) ≠ 0)
    {gB gInvB sB wB : B} {lam : K} (hΔ0 : lam ^ 2 - 4 ≠ 0)
    (hgB_inv : gB * gInvB = 1) (hgInvB_gB : gInvB * gB = 1) (hgB_add : gB + gInvB = lam • 1)
    (hsB_sq : sB * sB = 1) (hsB_gB : sB * gB = gInvB * sB) (hsB_gInvB : sB * gInvB = gB * sB)
    (hιB_sB : (ιB sB).unop = sB) (hιB_gB : (ιB gB).unop = gInvB) (hιB_gInvB : (ιB gInvB).unop = gB)
    (hwB_comm : ∀ b : B, wB * b = b * wB) (hwB_inv : (ιB wB).unop = wB)
    (hwB_pow_d : wB ^ d = 0) (hwB_pow_d1 : wB ^ (d - 1) ≠ 0) :
    IsCellularWith K ιB := by
  let Δ : K := lam ^ 2 - 4
  let half : K := (2 : K)⁻¹
  have h2half : (2 : K) * half = 1 := mul_inv_cancel₀ h2
  let f₁ : B := half • (1 + sB)
  let f₂ : B := half • (1 - sB)
  let yg : B := gB - gInvB
  have hf₁_idem : f₁ * f₁ = f₁ := by
    have hsq : (1 + sB) * (1 + sB) = (2 : K) • (1 + sB) := by
      simp [add_mul, mul_add, hsB_sq, two_smul]; abel
    dsimp only [f₁]
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
    congr 1; linear_combination half * h2half
  have hf₂_idem : f₂ * f₂ = f₂ := by
    have hsq : (1 - sB) * (1 - sB) = (2 : K) • (1 - sB) := by
      simp [sub_mul, mul_sub, hsB_sq, two_smul]; abel
    dsimp only [f₂]
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
    congr 1; linear_combination half * h2half
  have hf₁_f₂ : f₁ * f₂ = 0 := by
    dsimp only [f₁, f₂]
    rw [smul_mul_assoc, mul_smul_comm,
      show (1 + sB) * (1 - sB) = 0 by simp [add_mul, mul_sub, hsB_sq]; abel,
      smul_zero, smul_zero]
  have hf₂_f₁ : f₂ * f₁ = 0 := by
    dsimp only [f₁, f₂]
    rw [smul_mul_assoc, mul_smul_comm,
      show (1 - sB) * (1 + sB) = 0 by simp [sub_mul, mul_add, hsB_sq],
      smul_zero, smul_zero]
  have hf_sum : f₁ + f₂ = 1 := by
    dsimp only [f₁, f₂]
    rw [← smul_add, add_add_sub_cancel, ← two_smul K (1 : B), smul_smul, mul_comm, h2half,
      one_smul]
  have hyg_sB : yg * sB = -sB * yg := by
    dsimp only [yg]
    rw [sub_mul, neg_mul, mul_sub, hsB_gB, hsB_gInvB, neg_sub]
  have hyg_f₁ : yg * f₁ = f₂ * yg := by
    dsimp only [f₁, f₂]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_add yg 1 sB, sub_mul 1 sB yg, mul_one, one_mul, hyg_sB, neg_mul, sub_eq_add_neg]
  have hyg_f₂ : yg * f₂ = f₁ * yg := by
    dsimp only [f₁, f₂]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [mul_sub yg 1 sB, add_mul 1 sB yg, mul_one, one_mul, hyg_sB, neg_mul, sub_neg_eq_add]
  have hyg_sq : yg * yg = Δ • 1 := by
    have hsum_sq : (gB + gInvB) * (gB + gInvB) = (lam ^ 2) • 1 := by
      rw [hgB_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, sq]
    have hdiff : (gB + gInvB) * (gB + gInvB) - yg * yg = (4 : K) • 1 := by
      dsimp only [yg]
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, hgB_inv, hgInvB_gB]
      calc gB * gB + 1 + (1 + gInvB * gInvB) - (gB * gB - 1 - (1 - gInvB * gInvB))
          = (1 : B) + 1 + 1 + 1 := by abel
        _ = (4 : K) • 1 := by
          rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num]
          simp [add_smul]
    dsimp only [Δ]
    rw [sub_smul, ← hsum_sq, ← hdiff, sub_sub_cancel]
  have hιB_f₁ : (ιB f₁).unop = f₁ := by
    dsimp only [f₁]
    rw [map_smul, MulOpposite.unop_smul, map_add, MulOpposite.unop_add, map_one,
      MulOpposite.unop_one, hιB_sB]
  have hιB_f₂ : (ιB f₂).unop = f₂ := by
    dsimp only [f₂]
    rw [map_smul, MulOpposite.unop_smul, map_sub, MulOpposite.unop_sub, map_one,
      MulOpposite.unop_one, hιB_sB]
  have hιB_yg : (ιB yg).unop = -yg := by
    dsimp only [yg]
    rw [map_sub, MulOpposite.unop_sub, hιB_gB, hιB_gInvB, neg_sub]
  let cOdd : Fin 2 → Fin 2 → B := fun s t ↦
    if s = 0 then (if t = 0 then f₁ else -(f₁ * yg)) else (if t = 0 then f₂ * yg else (-Δ) • f₂)
  let φOdd : Fin 2 → Fin 2 → K := fun v s ↦
    if v = s then (if v = 0 then 1 else -Δ) else 0
  have hcOdd_inv (s t : Fin 2) : (ιB (cOdd s t)).unop = cOdd t s := by
    rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      rcases fin2_eq_zero_or_one t with rfl | rfl <;>
      simp only [cOdd, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    · exact hιB_f₁
    · rw [map_neg, MulOpposite.unop_neg, map_mul, MulOpposite.unop_mul, hιB_yg, hιB_f₁,
        neg_mul, neg_neg, hyg_f₁]
    · rw [map_mul, MulOpposite.unop_mul, hιB_yg, hιB_f₂, neg_mul, hyg_f₂]
    · rw [map_smul, MulOpposite.unop_smul, hιB_f₂]
  have hcOdd_mul (u v s t : Fin 2) :
      cOdd u v * cOdd s t = φOdd v s • cOdd u t := by
    have h1 : f₁ * yg * f₁ = 0 := by rw [← hyg_f₂, mul_assoc, hf₂_f₁, mul_zero]
    have h2' : f₂ * yg * f₂ = 0 := by rw [← hyg_f₁, mul_assoc, hf₁_f₂, mul_zero]
    have h3 : f₁ * yg * (f₂ * yg) = Δ • f₁ := by
      rw [← mul_assoc (f₁ * yg), mul_assoc f₁ yg f₂, hyg_f₂, ← mul_assoc f₁ f₁ yg,
        hf₁_idem, mul_assoc, hyg_sq, mul_smul_comm, mul_one]
    have h4 : f₂ * yg * (f₁ * yg) = Δ • f₂ := by
      rw [← mul_assoc (f₂ * yg), mul_assoc f₂ yg f₁, hyg_f₁, ← mul_assoc f₂ f₂ yg,
        hf₂_idem, mul_assoc, hyg_sq, mul_smul_comm, mul_one]
    rcases fin2_eq_zero_or_one u with rfl | rfl <;>
      rcases fin2_eq_zero_or_one v with rfl | rfl <;>
      rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      rcases fin2_eq_zero_or_one t with rfl | rfl <;>
      simp only [cOdd, φOdd, ↓reduceIte, Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one]
    · simp [hf₁_idem]
    · rw [mul_neg, ← mul_assoc, hf₁_idem, one_smul]
    · rw [← mul_assoc, hf₁_f₂, zero_mul, zero_smul]
    · rw [mul_smul_comm, hf₁_f₂, smul_zero, zero_smul]
    · rw [neg_mul, h1, neg_zero, zero_smul]
    · rw [neg_mul_neg, ← mul_assoc, h1, zero_mul, zero_smul]
    · rw [neg_mul, h3, ← neg_smul]
    · rw [neg_mul, mul_smul_comm, mul_assoc f₁ yg f₂, hyg_f₂, ← mul_assoc f₁ f₁ yg, hf₁_idem,
        ← smul_neg]
    · rw [mul_assoc f₂ yg f₁, hyg_f₁, ← mul_assoc f₂ f₂ yg, hf₂_idem, one_smul]
    · rw [mul_neg, h4, ← neg_smul, one_smul]
    · rw [← mul_assoc, h2', zero_mul, zero_smul]
    · rw [mul_smul_comm, h2', smul_zero, zero_smul]
    · rw [smul_mul_assoc, hf₂_f₁, smul_zero, zero_smul]
    · rw [smul_mul_assoc, mul_neg, ← mul_assoc, hf₂_f₁, zero_mul, neg_zero, smul_zero,
        zero_smul]
    · rw [smul_mul_assoc, ← mul_assoc, hf₂_idem]
    · rw [smul_mul_assoc, mul_smul_comm, hf₂_idem]
  have hone_cOdd : (1 : B) ∈ span K (Set.range fun p : Fin 2 × Fin 2 ↦ cOdd p.1 p.2) := by
    have h1 : (1 : B) = cOdd 0 0 + (-Δ)⁻¹ • cOdd 1 1 := by
      simp only [cOdd, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hΔ0), one_smul, hf_sum]
    rw [h1]
    exact add_mem (subset_span ⟨(0, 0), rfl⟩)
      (smul_mem _ _ (subset_span ⟨(1, 1), rfl⟩))
  have hφOdd_row (s₀' : Fin 2) :
      ∃ (v : Fin 2) (α : K), α ≠ 0 ∧ ∀ s, φOdd v s = if s = s₀' then α else 0 := by
    rcases fin2_eq_zero_or_one s₀' with rfl | rfl
    · refine ⟨0, 1, one_ne_zero, fun s ↦ ?_⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl <;> simp [φOdd]
    · refine ⟨1, -Δ, neg_ne_zero.mpr hΔ0, fun s ↦ ?_⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl <;> simp [φOdd]
  have hφOdd_col (t₀' : Fin 2) :
      ∃ (u : Fin 2) (β : K), β ≠ 0 ∧ ∀ t, φOdd t u = if t = t₀' then β else 0 := by
    rcases fin2_eq_zero_or_one t₀' with rfl | rfl
    · refine ⟨0, 1, one_ne_zero, fun t ↦ ?_⟩
      rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [φOdd]
    · refine ⟨1, -Δ, neg_ne_zero.mpr hΔ0, fun t ↦ ?_⟩
      rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [φOdd]
  exact isCellularWith_of_nilpotent_twoByTwo_tower d ιB hfinrank wB cOdd φOdd
    hwB_comm hwB_inv hwB_pow_d hwB_pow_d1 hcOdd_inv hcOdd_mul hone_cOdd
    hφOdd_row hφOdd_col

/-! ### 3. Chinese Remainder Bijection and Nonvanishing Product Lemma -/

/-- Chinese remainder bijection `ZMod d × ZMod m → ZMod (d * m)` given by
`(i, j) ↦ i.val * m + j.val * d` when `Nat.Coprime d m`. -/
theorem zmod_crt_bijective {d m : ℕ} [NeZero d] [NeZero m] (hcop : Nat.Coprime d m) :
    Function.Bijective (fun p : ZMod d × ZMod m ↦
      ((p.1.val * m + p.2.val * d : ℕ) : ZMod (d * m))) := by
  have hcard : Fintype.card (ZMod d × ZMod m) = Fintype.card (ZMod (d * m)) := by
    simp [ZMod.card]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ ?_, hcard⟩
  dsimp only at h
  have hcast_d : i₁ * (m : ZMod d) = i₂ * (m : ZMod d) := by
    have hc : ((i₁.val * m + j₁.val * d : ℕ) : ZMod d) =
        ((i₂.val * m + j₂.val * d : ℕ) : ZMod d) := by
      rw [← map_natCast (ZMod.castHom (dvd_mul_right d m) (ZMod d)),
        ← map_natCast (ZMod.castHom (dvd_mul_right d m) (ZMod d)), h]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, mul_zero, add_zero, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
    exact hc
  have hi_eq : i₁ = i₂ := by
    let um : (ZMod d)ˣ := ZMod.unitOfCoprime m hcop.symm
    have hmul := congrArg (· * (↑um⁻¹ : ZMod d)) hcast_d
    have hu : (m : ZMod d) * (↑um⁻¹ : ZMod d) = 1 := Units.mul_inv um
    simpa [mul_assoc, hu] using hmul
  have hcast_m : j₁ * (d : ZMod m) = j₂ * (d : ZMod m) := by
    have hc : ((i₁.val * m + j₁.val * d : ℕ) : ZMod m) =
        ((i₂.val * m + j₂.val * d : ℕ) : ZMod m) := by
      rw [← map_natCast (ZMod.castHom (dvd_mul_left m d) (ZMod m)),
        ← map_natCast (ZMod.castHom (dvd_mul_left m d) (ZMod m)), h]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, mul_zero, zero_add, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
    exact hc
  have hj_eq : j₁ = j₂ := by
    let ud : (ZMod m)ˣ := ZMod.unitOfCoprime d hcop
    have hmul := congrArg (· * (↑ud⁻¹ : ZMod m)) hcast_m
    have hu : (d : ZMod m) * (↑ud⁻¹ : ZMod m) = 1 := Units.mul_inv ud
    simpa [mul_assoc, hu] using hmul
  exact Prod.ext hi_eq hj_eq

/-- Product of a nonzero `ZMod d`-rotation linear combination with a nonzero `ZMod m`-rotation
element in `MonoidAlgebra K (DihedralGroup (d * m))` is nonzero when `Nat.Coprime d m`. -/
theorem mul_ne_zero_of_crt_rotations {K : Type*} [Field K] {d m : ℕ} [NeZero d]
    [NeZero m] (hcop : Nat.Coprime d m) (c : ZMod d → K)
    {e : MonoidAlgebra K (DihedralGroup (d * m))}
    (he_span : e ∈ span K (Set.range fun j : ZMod m ↦
      MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) (1 : K)))
    (hc : ∃ i₀, c i₀ ≠ 0) (he0 : e ≠ 0) :
    (∑ i : ZMod d, c i • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) (1 : K)) * e ≠
      0 := by
  classical
  let A := MonoidAlgebra K (DihedralGroup (d * m))
  have : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let gFun : ZMod m → A := fun j ↦
    MonoidAlgebra.single (r ((j.val * d : ℕ) : ZMod (d * m))) 1
  obtain ⟨b, rfl⟩ : ∃ b : ZMod m → K, e = ∑ j : ZMod m, b j • gFun j := by
    refine span_induction (fun _ hx ↦ ?_) ⟨0, by simp⟩
      (by
        rintro _ _ _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        exact ⟨b₁ + b₂, by simp [add_smul, Finset.sum_add_distrib]⟩)
      (by
        rintro r₀ _ _ ⟨b₁, rfl⟩
        exact ⟨fun j ↦ r₀ * b₁ j, by simp [Finset.smul_sum, mul_smul]⟩) he_span
    rcases hx with ⟨j₀, rfl⟩
    exact ⟨fun j ↦ if j = j₀ then 1 else 0, by simp [gFun]⟩
  obtain ⟨j₀, hbj₀⟩ : ∃ j₀, b j₀ ≠ 0 := by
    by_contra! hall
    exact he0 (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul])
  obtain ⟨i₀, hci₀⟩ := hc
  have hbij := (zmod_crt_bijective hcop).1
  intro hprod0
  have hcoeff := congrArg (fun u : A ↦
    u.coeff (r ((i₀.val * m + j₀.val * d : ℕ) : ZMod (d * m)))) hprod0
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  have hexp : (∑ i : ZMod d,
      c i • MonoidAlgebra.single (r ((i.val * m : ℕ) : ZMod (d * m))) (1 : K)) *
      (∑ j : ZMod m, b j • gFun j) =
      ∑ p : ZMod d × ZMod m, (c p.1 * b p.2) •
        MonoidAlgebra.single (r ((p.1.val * m + p.2.val * d : ℕ) : ZMod (d * m))) (1 : K) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [gFun]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, MonoidAlgebra.single_mul_single, r_mul_r,
      one_mul, ← Nat.cast_add]
  have hcoeff_sum : ∀ (s : Finset (ZMod d × ZMod m)) (f : ZMod d × ZMod m → A),
      (∑ p ∈ s, f p).coeff (r ((i₀.val * m + j₀.val * d : ℕ) : ZMod (d * m))) =
        ∑ p ∈ s, (f p).coeff (r ((i₀.val * m + j₀.val * d : ℕ) : ZMod (d * m))) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hexp, hcoeff_sum, Finset.sum_eq_single (i₀, j₀)] at hcoeff
  · simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoeff
    exact mul_ne_zero hci₀ hbj₀ hcoeff
  · intro ⟨i, j⟩ _ hne
    have hne_r : r ((i.val * m + j.val * d : ℕ) : ZMod (d * m)) ≠
        r ((i₀.val * m + j₀.val * d : ℕ) : ZMod (d * m)) := fun hr ↦
      hne (hbij (r.inj hr))
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hne_r.symm, smul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end DihedralGroup
