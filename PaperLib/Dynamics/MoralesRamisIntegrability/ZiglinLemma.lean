module

public import PaperLib.Dynamics.MoralesRamisIntegrability.AnalyticTaylorSeries
public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability
public import PaperLib.Dynamics.MoralesRamisIntegrability.SymplecticStabilizer

import PaperLib.Dynamics.MoralesRamisIntegrability.ZiglinReduction
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Ziglin's Lemma for Complex-Meromorphic Liouville Families

Given a complex-meromorphic Liouville family $F_0, \dots, F_{n-1}$ on a complex phase domain $D$
with regular locus $R$ and independence locus $W$, together with a family of local diffeomorphisms
$\Psi_w$ fixing a basepoint $z_0 \in D$ with symplectic linearizations
$M_w \in \mathrm{Sp}_{2n}(\mathbb{C})$ preserving each $F_i$ on $R$, Ziglin's
leading-homogeneous-part reduction produces $n$ algebraically independent, Poisson-commuting
rational functions on $\mathbb{C}^{2n}$ stabilized by every $M_w$, and therefore proves that the
generated monodromy subgroup $\langle M_w \rangle \le \mathrm{Sp}_{2n}(\mathbb{C})$ is virtually
abelian.

## Main declarations

- `Dynamics.virtuallyAbelian_of_meromorphicLiouville_monodromy`: virtual commutativity of the
  symplectic monodromy group preserving a complex-meromorphic Liouville family around a basepoint
  $z_0 \in D$.
-/

@[expose] public section

namespace Dynamics

open scoped Topology

section ZiglinInduction

private lemma ziglin_strong_induction {n : ℕ} {ι : Type*}
    {ψ : ι → (Fin n ⊕ Fin n → ℂ) → (Fin n ⊕ Fin n → ℂ)}
    {M : ι → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM : ∀ w, IsSymplecticMatrix (M w))
    (hψ0 : ∀ w, ψ w 0 = 0)
    (hψd : ∀ w, HasFDerivAt (ψ w) (Matrix.mulVecLin (M w)).toContinuousLinearMap 0) :
    ∀ δ : ℕ, ∀ (P Q : Fin n → (Fin n ⊕ Fin n → ℂ) → ℂ) (e : Fin n → Fin n ⊕ Fin n),
      (∀ i, AnalyticAt ℂ (P i) 0) →
      (∀ i, AnalyticAt ℂ (Q i) 0) →
      (∀ w i, ∀ᶠ x in 𝓝 0, P i (ψ w x) * Q i x = P i x * Q i (ψ w x)) →
      (∀ i j, serRationalBracket (taylorSeries (P i)) (taylorSeries (Q i))
        (taylorSeries (P j)) (taylorSeries (Q j)) = 0) →
      jacMinor (fun i ↦ taylorSeries (P i)) (fun i ↦ taylorSeries (Q i)) e ≠ 0 →
      ((jacMinor (fun i ↦ taylorSeries (P i)) (fun i ↦ taylorSeries (Q i)) e).order.toNat + n) -
        (∑ i : Fin n, ((taylorSeries (P i)).order.toNat + (taylorSeries (Q i)).order.toNat)) = δ →
      ∃ A : Subgroup (Subgroup.closure (Set.range fun w ↦ (hM w).toGL)),
        (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
        Finite ((Subgroup.closure (Set.range fun w ↦ (hM w).toGL)) ⧸ A) := by
  intro δ
  induction δ using Nat.strongRecOn with
  | ind δ ih =>
    intro P Q e hP_an hQ_an hinv hbr hJ hδ
    let σ := Fin n ⊕ Fin n
    let f : Fin n → MvPowerSeries σ ℂ := fun i ↦ taylorSeries (P i)
    let g : Fin n → MvPowerSeries σ ℂ := fun i ↦ taylorSeries (Q i)
    obtain ⟨hfg_ne, hord_le⟩ := ne_zero_and_order_bound_of_jacMinor_ne_zero hJ
    let a : Fin n → ℕ := fun i ↦ (f i).order.toNat
    let b : Fin n → ℕ := fun i ↦ (g i).order.toNat
    let p : Fin n → MvPolynomial σ ℂ := fun i ↦ homogPoly (a i) (f i)
    let q : Fin n → MvPolynomial σ ℂ := fun i ↦ homogPoly (b i) (g i)
    have hp_hom : ∀ i, (p i).IsHomogeneous (a i) := fun i ↦ isHomogeneous_homogPoly (a i) (f i)
    have hq_hom : ∀ i, (q i).IsHomogeneous (b i) := fun i ↦ isHomogeneous_homogPoly (b i) (g i)
    have hq_ne : ∀ i, q i ≠ 0 := fun i ↦ homogPoly_order_ne_zero (hfg_ne i).2
    let ιR := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
    let r : Fin n → FractionRing (MvPolynomial σ ℂ) := fun i ↦ ιR (p i) / ιR (q i)
    by_cases hind : AlgebraicIndependent ℂ r
    · -- Base case: leading homogeneous rational functions are algebraically independent
      have hab_pos : ∀ i : Fin n, 1 ≤ a i + b i := by
        intro i
        by_contra h0
        have ha0 : a i = 0 := by omega
        have hb0 : b i = 0 := by omega
        have hpC : p i = MvPolynomial.C ((p i).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le (ha0 ▸ hp_hom i)))
        have hqC : q i = MvPolynomial.C ((q i).coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le (hb0 ▸ hq_hom i)))
        have hc_ne : (q i).coeff 0 ≠ 0 := fun h ↦ hq_ne i (by rw [hqC, h, map_zero])
        let c : ℂ := (p i).coeff 0 / (q i).coeff 0
        have hri : r i = algebraMap ℂ _ c := by
          dsimp [r, c]
          rw [map_div₀]
          conv_lhs => rw [hpC, hqC]
          rfl
        have hann : MvPolynomial.aeval r (MvPolynomial.X i - MvPolynomial.C c) = 0 := by
          simp [hri]
        have hne_poly : (MvPolynomial.X i - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
          intro hzero
          have hc1 := congrArg (fun F : MvPolynomial (Fin n) ℂ ↦ F.coeff (Finsupp.single i 1)) hzero
          have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at hc1
        exact hne_poly (algebraicIndependent_iff.mp hind _ hann)
      have hcomm_poly : ∀ i j : Fin n, polyRationalBracket (p i) (q i) (p j) (q j) = 0 := by
        intro i j
        have hi := homogPoly_serRationalGrad (hfg_ne i).1 (hfg_ne i).2 (hab_pos i)
        have hj := homogPoly_serRationalGrad (hfg_ne j).1 (hfg_ne j).2 (hab_pos j)
        let di := a i + b i - 1
        let dj := a j + b j - 1
        have h0 := congrArg (homogPoly (di + dj)) (hbr i j)
        rw [homogPoly_zero, serRationalBracket_apply, homogPoly_sum] at h0
        rw [polyRationalBracket_def, polyPoissonBracket_def, polyPoissonBracket_def,
          polyPoissonBracket_def, polyPoissonBracket_def,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← h0]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [homogPoly_sub,
          homogPoly_mul_of_le_order (hi (Sum.inr l)).1 (hj (Sum.inl l)).1,
          homogPoly_mul_of_le_order (hi (Sum.inl l)).1 (hj (Sum.inr l)).1,
          (hi (Sum.inr l)).2, (hj (Sum.inl l)).2, (hi (Sum.inl l)).2, (hj (Sum.inr l)).2]
        ring
      have hindep_grad := exists_linearIndependent_polyRationalGrad hq_ne hind
      have hH_le : Subgroup.closure (Set.range fun w ↦ (hM w).toGL) ≤
          symplecticRationalStabilizer p q hq_ne := by
        rw [Subgroup.closure_le]
        rintro _ ⟨w, rfl⟩
        change (hM w).toGL ∈ symplecticRationalStabilizer p q hq_ne
        rw [mem_symplecticRationalStabilizer]
        refine ⟨hM w, fun i y ↦ ?_⟩
        have hPi_lim := tendsto_radial_comp_homogPoly (hP_an i) (order_eq_coe_toNat (hfg_ne i).1).ge
          (hψ0 w) (hψd w) y
        have hQi_lim := tendsto_radial_comp_homogPoly (hQ_an i) (order_eq_coe_toNat (hfg_ne i).2).ge
          (hψ0 w) (hψd w) y
        have hid : HasFDerivAt (id : (σ → ℂ) → (σ → ℂ))
            (Matrix.mulVecLin (1 : Matrix σ σ ℂ)).toContinuousLinearMap 0 := by
          convert hasFDerivAt_id (𝕜 := ℂ) (0 : σ → ℂ) using 1
          apply ContinuousLinearMap.ext
          intro x
          simp
        have hPi_id := tendsto_radial_comp_homogPoly (hP_an i) (order_eq_coe_toNat (hfg_ne i).1).ge
          (ψ := id) (A := 1) rfl hid y
        have hQi_id := tendsto_radial_comp_homogPoly (hQ_an i) (order_eq_coe_toNat (hfg_ne i).2).ge
          (ψ := id) (A := 1) rfl hid y
        have hlim1 := hPi_lim.mul hQi_id
        have hlim2 := hPi_id.mul hQi_lim
        have hev_eq :
            (fun t : ℂ ↦ ((t ^ a i)⁻¹ * P i (ψ w (t • y))) * ((t ^ b i)⁻¹ * Q i (t • y)))
            =ᶠ[𝓝[≠] (0 : ℂ)]
            (fun t : ℂ ↦ ((t ^ a i)⁻¹ * P i (t • y)) * ((t ^ b i)⁻¹ * Q i (ψ w (t • y)))) := by
          have hcont : Filter.Tendsto (fun t : ℂ ↦ t • y) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            have h0 : Continuous fun t : ℂ ↦ t • y := continuous_id.smul continuous_const
            have ht := h0.tendsto (0 : ℂ)
            rw [zero_smul] at ht
            exact ht.mono_left nhdsWithin_le_nhds
          filter_upwards [hcont (hinv w i)] with t ht
          have hmul : P i (ψ w (t • y)) * Q i (t • y) = P i (t • y) * Q i (ψ w (t • y)) := ht
          calc
            ((t ^ a i)⁻¹ * P i (ψ w (t • y))) * ((t ^ b i)⁻¹ * Q i (t • y))
                = (t ^ a i)⁻¹ * (t ^ b i)⁻¹ * (P i (ψ w (t • y)) * Q i (t • y)) := by ring
            _ = (t ^ a i)⁻¹ * (t ^ b i)⁻¹ * (P i (t • y) * Q i (ψ w (t • y))) := by rw [hmul]
            _ = ((t ^ a i)⁻¹ * P i (t • y)) * ((t ^ b i)⁻¹ * Q i (ψ w (t • y))) := by ring
        have huniq := tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2
        simp only [Matrix.one_mulVec, IsSymplecticMatrix.toGL_val] at huniq ⊢
        exact huniq
      exact virtuallyAbelian_of_le_symplecticRationalStabilizer hq_ne hcomm_poly hindep_grad hH_le
    · -- Inductive step: weight-homogeneous annihilator drops the defect δ strictly
      obtain ⟨W, H, j, hH_ne, hH_wh, hH_zero, hpd_ne⟩ :=
        exists_min_weightHomog_annihilator hp_hom hq_hom hq_ne hind
      let d : Fin n → ℕ := fun i ↦ H.support.sup fun m ↦ m i
      have hd_le : ∀ m ∈ H.support, ∀ i, m i ≤ d i := fun m hm i ↦
        Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) hm
      have hdj_pos : 1 ≤ d j := by
        have hsupp_pd : (MvPolynomial.pderiv j H).support.Nonempty := by
          refine MvPolynomial.support_nonempty.mpr fun h0 ↦ hpd_ne (by rw [h0, map_zero])
        obtain ⟨m, hm⟩ := hsupp_pd
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hm_supp : m + Finsupp.single j 1 ∈ H.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
        have h1 := hd_le _ hm_supp j
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h1
        omega
      let P'_j : (σ → ℂ) → ℂ := fun x ↦
        ∑ m ∈ H.support, H.coeff m * ∏ i : Fin n, P i x ^ m i * Q i x ^ (d i - m i)
      let Q'_j : (σ → ℂ) → ℂ := fun x ↦ ∏ i : Fin n, Q i x ^ d i
      let P' := Function.update P j P'_j
      let Q' := Function.update Q j Q'_j
      have hP'_j_an : AnalyticAt ℂ P'_j 0 := by
        refine Finset.analyticAt_fun_sum H.support fun m _ ↦ ?_
        refine analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
        exact ((hP_an i).fun_pow (m i)).mul ((hQ_an i).fun_pow (d i - m i))
      have hQ'_j_an : AnalyticAt ℂ Q'_j 0 :=
        Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ (hQ_an i).fun_pow (d i)
      have hP'_an : ∀ i, AnalyticAt ℂ (P' i) 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa [P'] using hP'_j_an
        · simpa [P', Function.update_of_ne hij] using hP_an i
      have hQ'_an : ∀ i, AnalyticAt ℂ (Q' i) 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa [Q'] using hQ'_j_an
        · simpa [Q', Function.update_of_ne hij] using hQ_an i
      have hinv' : ∀ w i, ∀ᶠ x in 𝓝 0, P' i (ψ w x) * Q' i x = P' i x * Q' i (ψ w x) := by
        intro w i
        by_cases hij : i = j
        · subst hij
          simp only [P', Q', Function.update_self]
          have hall : ∀ᶠ x in 𝓝 0, ∀ l : Fin n, P l (ψ w x) * Q l x = P l x * Q l (ψ w x) :=
            Filter.eventually_all.mpr fun l ↦ hinv w l
          filter_upwards [hall] with x hx
          dsimp [P'_j, Q'_j]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [mul_assoc, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          have hle : m l ≤ d l := hd_le m hm l
          have hsplit : d l = m l + (d l - m l) := (Nat.add_sub_of_le hle).symm
          have hpow1 : Q l x ^ d l = Q l x ^ m l * Q l x ^ (d l - m l) := by
            conv_lhs => rw [hsplit, pow_add]
          have hpow2 : Q l (ψ w x) ^ d l = Q l (ψ w x) ^ m l * Q l (ψ w x) ^ (d l - m l) := by
            conv_lhs => rw [hsplit, pow_add]
          calc
            P l (ψ w x) ^ m l * Q l (ψ w x) ^ (d l - m l) * Q l x ^ d l
                = (P l (ψ w x) * Q l x) ^ m l *
                    (Q l (ψ w x) ^ (d l - m l) * Q l x ^ (d l - m l)) := by
                  rw [hpow1, mul_pow]
                  ring
            _ = (P l x * Q l (ψ w x)) ^ m l *
                    (Q l (ψ w x) ^ (d l - m l) * Q l x ^ (d l - m l)) := by rw [hx l]
            _ = P l x ^ m l * Q l x ^ (d l - m l) * Q l (ψ w x) ^ d l := by
                  rw [hpow2, mul_pow]
                  ring
        · simp only [P', Q', Function.update_of_ne hij]
          exact hinv w i
      have hf'_j : taylorSeries P'_j =
          ∑ m ∈ H.support, MvPowerSeries.C (H.coeff m) *
            ∏ i : Fin n, f i ^ m i * g i ^ (d i - m i) := by
        dsimp [P'_j]
        have hfac_an : ∀ (m : Fin n →₀ ℕ) (i : Fin n),
            AnalyticAt ℂ (fun x ↦ P i x ^ m i * Q i x ^ (d i - m i)) 0 := fun m i ↦
          ((hP_an i).fun_pow (m i)).mul ((hQ_an i).fun_pow (d i - m i))
        have hprod_an : ∀ m : Fin n →₀ ℕ,
            AnalyticAt ℂ (fun x ↦ ∏ i : Fin n, P i x ^ m i * Q i x ^ (d i - m i)) 0 := fun m ↦
          Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hfac_an m i
        have hterm_an : ∀ m : Fin n →₀ ℕ,
            AnalyticAt ℂ (fun x ↦ H.coeff m * ∏ i : Fin n, P i x ^ m i * Q i x ^ (d i - m i)) 0 :=
          fun m ↦ analyticAt_const.mul (hprod_an m)
        rw [taylorSeries_sum H.support fun m _ ↦ hterm_an m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [taylorSeries_mul analyticAt_const (hprod_an m),
          taylorSeries_const, taylorSeries_prod Finset.univ fun i _ ↦ hfac_an m i]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [taylorSeries_mul ((hP_an i).fun_pow (m i)) ((hQ_an i).fun_pow (d i - m i)),
          taylorSeries_pow (hP_an i), taylorSeries_pow (hQ_an i)]
      have hg'_j : taylorSeries Q'_j = ∏ i : Fin n, g i ^ d i := by
        dsimp [Q'_j]
        rw [taylorSeries_prod Finset.univ fun i _ ↦ (hQ_an i).fun_pow (d i)]
        refine Finset.prod_congr rfl fun i _ ↦ taylorSeries_pow (hQ_an i) (d i)
      let f' : Fin n → MvPowerSeries σ ℂ := fun i ↦ taylorSeries (P' i)
      let g' : Fin n → MvPowerSeries σ ℂ := fun i ↦ taylorSeries (Q' i)
      have hf'_upd : f' = Function.update f j (taylorSeries P'_j) := by
        ext i; by_cases hij : i = j <;> simp [f', f, P', hij]
      have hg'_upd : g' = Function.update g j (taylorSeries Q'_j) := by
        ext i; by_cases hij : i = j <;> simp [g', g, Q', hij]
      let V : Fin n → MvPowerSeries σ ℂ := fun i ↦
        (∏ l ∈ Finset.univ.erase i, g l ^ d l) * g i ^ (d i - 1)
      let Cser : Fin n → MvPowerSeries σ ℂ := fun i ↦
        ∑ m ∈ H.support,
          MvPowerSeries.C (H.coeff m * (m i : ℂ)) *
            (f i ^ (m i - 1) * g i ^ (d i - m i)) *
            ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)
      let A : Fin n → MvPowerSeries σ ℂ := fun i ↦ if d i = 0 then 0 else V i * Cser i
      have hlin : ∀ k : σ,
          serRationalGrad (taylorSeries P'_j) (taylorSeries Q'_j) k =
            ∑ i : Fin n, A i * serRationalGrad (f i) (g i) k := fun k ↦ by
        rw [hf'_j, hg'_j]
        exact serRationalGrad_linear_comb f g H d hd_le k
      have hbr' : ∀ i₁ i₂, serRationalBracket (f' i₁) (g' i₁) (f' i₂) (g' i₂) = 0 := by
        rw [hf'_upd, hg'_upd]
        exact serRationalBracket_update_zero hbr j _ _ A hlin
      have hJ'_eq : jacMinor f' g' e = A j * jacMinor f g e := by
        rw [hf'_upd, hg'_upd]
        exact jacMinor_update_eq_mul j _ _ A hlin
      -- Compute exact degrees of cleared terms
      have hm_supp_ne : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hH_ne
      obtain ⟨m₀, hm₀⟩ := hm_supp_ne
      let N₀ : ℕ := ∑ i : Fin n, (m₀ i * a i + (d i - m₀ i) * b i)
      have hdeg_m : ∀ m ∈ H.support, ∑ i : Fin n, (m i * a i + (d i - m i) * b i) = N₀ := by
        intro m hm
        apply Nat.cast_injective (R := ℤ)
        have h1 : ∀ k ∈ H.support,
            ((∑ i : Fin n, (k i * a i + (d i - k i) * b i) : ℕ) : ℤ) =
              (∑ i : Fin n, (d i : ℤ) * (b i : ℤ)) +
                monWeight (fun i ↦ (a i : ℤ) - (b i : ℤ)) k := by
          intro k hk
          simp only [monWeight_apply, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_sub (hd_le k hk i)]
          ring
        rw [h1 m hm, h1 m₀ hm₀, hH_wh m hm, hH_wh m₀ hm₀]
      have ha_le_N₀ : a j ≤ N₀ := by
        have hsupp_pd : (MvPolynomial.pderiv j H).support.Nonempty :=
          MvPolynomial.support_nonempty.mpr fun h0 ↦ hpd_ne (by rw [h0, map_zero])
        obtain ⟨m, hm⟩ := hsupp_pd
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        let m1 : Fin n →₀ ℕ := m + Finsupp.single j 1
        have hm_supp : m1 ∈ H.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
        rw [← hdeg_m m1 hm_supp]
        calc
          a j ≤ m1 j * a j + (d j - m1 j) * b j := by
              simp only [m1, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
              nlinarith
          _ ≤ ∑ i : Fin n, (m1 i * a i + (d i - m1 i) * b i) :=
              Finset.single_le_sum (f := fun i ↦ m1 i * a i + (d i - m1 i) * b i)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      -- Order and leading component of Cser j
      have hCser_le : ((N₀ - a j : ℕ) : ℕ∞) ≤ (Cser j).order := by
        refine le_order_sum H.support fun m hm ↦ ?_
        by_cases hmj : m j = 0
        · simp [hmj]
        · have hmj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
          have hord_term :
              (MvPowerSeries.C (H.coeff m * (m j : ℂ)) * (f j ^ (m j - 1) * g j ^ (d j - m j)) *
                ∏ l ∈ Finset.univ.erase j, f l ^ m l * g l ^ (d l - m l)).order =
              ((N₀ - a j : ℕ) : ℕ∞) := by
            have hcoeff_ne :
                MvPowerSeries.C (H.coeff m * (m j : ℂ)) ≠ (0 : MvPowerSeries σ ℂ) := by
              intro h0
              have hc := congrArg (MvPowerSeries.coeff 0) h0
              rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero] at hc
              have hmj_c : (m j : ℂ) ≠ 0 := by exact_mod_cast hmj
              exact MvPolynomial.mem_support_iff.mp hm ((mul_eq_zero.mp hc).resolve_right hmj_c)
            have h1_ne : f j ^ (m j - 1) * g j ^ (d j - m j) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ (hfg_ne j).1) (pow_ne_zero _ (hfg_ne j).2)
            have h2_ne : (∏ l ∈ Finset.univ.erase j, f l ^ m l * g l ^ (d l - m l)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun l _ ↦
                mul_ne_zero (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2)
            rw [order_eq_coe_toNat (mul_ne_zero (mul_ne_zero hcoeff_ne h1_ne) h2_ne)]
            congr 1
            have hC0 :
                (MvPowerSeries.C (H.coeff m * (m j : ℂ)) : MvPowerSeries σ ℂ).order.toNat = 0 := by
              have hle :
                  (MvPowerSeries.C (H.coeff m * (m j : ℂ)) : MvPowerSeries σ ℂ).order ≤ 0 := by
                have hc : MvPowerSeries.coeff (0 : σ →₀ ℕ)
                    (MvPowerSeries.C (H.coeff m * (m j : ℂ))) ≠ 0 := by
                  rw [MvPowerSeries.coeff_zero_C]
                  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (by exact_mod_cast hmj)
                simpa using MvPowerSeries.order_le hc
              rw [le_zero_iff.mp hle]
              rfl
            rw [order_mul_toNat (mul_ne_zero hcoeff_ne h1_ne) h2_ne,
              order_mul_toNat hcoeff_ne h1_ne, hC0, zero_add,
              order_mul_toNat (pow_ne_zero _ (hfg_ne j).1) (pow_ne_zero _ (hfg_ne j).2),
              order_pow_toNat (hfg_ne j).1, order_pow_toNat (hfg_ne j).2,
              order_prod_toNat _ fun l _ ↦
                mul_ne_zero (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2)]
            have hsum_er :
                (∑ l ∈ Finset.univ.erase j, (f l ^ m l * g l ^ (d l - m l)).order.toNat) =
                ∑ l ∈ Finset.univ.erase j, (m l * a l + (d l - m l) * b l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [order_mul_toNat (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2),
                order_pow_toNat (hfg_ne l).1, order_pow_toNat (hfg_ne l).2]
            rw [hsum_er]
            have htot := hdeg_m m hm
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ m i * a i + (d i - m i) * b i)
              (Finset.mem_univ j)] at htot
            have hmul_sub : (m j - 1) * a j + a j = m j * a j := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hmj1]
            change (m j - 1) * a j + (d j - m j) * b j + _ = N₀ - a j
            omega
          exact hord_term.ge
      have hCser_hom_ne : homogPoly (N₀ - a j) (Cser j) ≠ 0 := by
        -- Compare with cleared polynomial of pderiv j H
        let d' : Fin n → ℕ := Function.update d j (d j - 1)
        have hd'_le : ∀ m' ∈ (MvPolynomial.pderiv j H).support, ∀ i, m' i ≤ d' i := by
          intro m' hm' i
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
          have hm_supp : m' + Finsupp.single j 1 ∈ H.support :=
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm')
          have h1 := hd_le _ hm_supp i
          by_cases hij : i = j
          · subst hij
            simp only [d', Function.update_self, Finsupp.add_apply, Finsupp.single_apply,
              ↓reduceIte] at h1 ⊢
            omega
          · simp only [d', Function.update_of_ne hij, Finsupp.add_apply, Finsupp.single_apply,
              Ne.symm hij, ↓reduceIte, add_zero] at h1 ⊢
            exact h1
        have hcl_pd := cleared_poly_aeval p q hq_ne (MvPolynomial.pderiv j H) d' hd'_le
        have hprod_ne : (∏ i : Fin n, ιR (q i) ^ d' i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦
            pow_ne_zero _ (fun h0 ↦ hq_ne i (IsFractionRing.injective (MvPolynomial σ ℂ)
              (FractionRing (MvPolynomial σ ℂ)) (by rw [map_zero]; exact h0)))
        have hcl_poly_ne : (∑ m' ∈ (MvPolynomial.pderiv j H).support,
            MvPolynomial.C ((MvPolynomial.pderiv j H).coeff m') *
              ∏ i : Fin n, p i ^ m' i * q i ^ (d' i - m' i)) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hcl_pd
          exact hpd_ne ((mul_eq_zero.mp hcl_pd).resolve_left hprod_ne)
        have heq_hom : homogPoly (N₀ - a j) (Cser j) =
            ∑ m' ∈ (MvPolynomial.pderiv j H).support,
              MvPolynomial.C ((MvPolynomial.pderiv j H).coeff m') *
                ∏ i : Fin n, p i ^ m' i * q i ^ (d' i - m' i) := by
          rw [homogPoly_sum]
          have hterm_hom : ∀ m ∈ H.support,
              homogPoly (N₀ - a j)
                (MvPowerSeries.C (H.coeff m * (m j : ℂ)) * (f j ^ (m j - 1) * g j ^ (d j - m j)) *
                  ∏ l ∈ Finset.univ.erase j, f l ^ m l * g l ^ (d l - m l)) =
              if m j = 0 then 0 else
                MvPolynomial.C (H.coeff m * (m j : ℂ)) *
                  (p j ^ (m j - 1) * q j ^ (d j - m j)) *
                  ∏ l ∈ Finset.univ.erase j, p l ^ m l * q l ^ (d l - m l) := by
            intro m hm
            by_cases hmj : m j = 0
            · simp [hmj, homogPoly_zero]
            · simp only [hmj, ↓reduceIte]
              have hmj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
              have hN_split : N₀ - a j =
                  ((m j - 1) * a j + (d j - m j) * b j) +
                    ∑ l ∈ Finset.univ.erase j, (m l * a l + (d l - m l) * b l) := by
                have htot := hdeg_m m hm
                rw [← Finset.add_sum_erase Finset.univ (fun i ↦ m i * a i + (d i - m i) * b i)
                  (Finset.mem_univ j)] at htot
                have hmul_sub : (m j - 1) * a j + a j = m j * a j := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hmj1]
                omega
              rw [mul_assoc, homogPoly_C_mul, hN_split]
              have hle1 : (((m j - 1) * a j + (d j - m j) * b j : ℕ) : ℕ∞) ≤
                  (f j ^ (m j - 1) * g j ^ (d j - m j)).order := by
                rw [order_eq_coe_toNat (mul_ne_zero (pow_ne_zero _ (hfg_ne j).1)
                    (pow_ne_zero _ (hfg_ne j).2)),
                  order_mul_toNat (pow_ne_zero _ (hfg_ne j).1) (pow_ne_zero _ (hfg_ne j).2),
                  order_pow_toNat (hfg_ne j).1, order_pow_toNat (hfg_ne j).2]
              have hle2 :
                  ((∑ l ∈ Finset.univ.erase j, (m l * a l + (d l - m l) * b l) : ℕ) : ℕ∞) ≤
                  (∏ l ∈ Finset.univ.erase j, f l ^ m l * g l ^ (d l - m l)).order := by
                rw [order_eq_coe_toNat (Finset.prod_ne_zero_iff.mpr fun l _ ↦
                    mul_ne_zero (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2)),
                  order_prod_toNat _ fun l _ ↦
                    mul_ne_zero (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2)]
                exact Nat.cast_le.mpr (le_of_eq (Finset.sum_congr rfl fun l _ ↦ by
                  rw [order_mul_toNat (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2),
                    order_pow_toNat (hfg_ne l).1, order_pow_toNat (hfg_ne l).2]))
              rw [homogPoly_mul_of_le_order hle1 hle2,
                homogPoly_mul_of_le_order
                  (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne j).1),
                    order_pow_toNat (hfg_ne j).1])
                  (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne j).2),
                    order_pow_toNat (hfg_ne j).2]),
                homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne j).1).ge,
                homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne j).2).ge,
                homogPoly_prod_of_le_order _ fun l _ ↦ by
                  rw [order_eq_coe_toNat (mul_ne_zero (pow_ne_zero _ (hfg_ne l).1)
                      (pow_ne_zero _ (hfg_ne l).2)),
                    order_mul_toNat (pow_ne_zero _ (hfg_ne l).1) (pow_ne_zero _ (hfg_ne l).2),
                    order_pow_toNat (hfg_ne l).1, order_pow_toNat (hfg_ne l).2]]
              rw [← mul_assoc]
              congr 1
              refine Finset.prod_congr rfl fun l _ ↦ ?_
              rw [homogPoly_mul_of_le_order
                (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne l).1),
                  order_pow_toNat (hfg_ne l).1])
                (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne l).2),
                  order_pow_toNat (hfg_ne l).2]),
                homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne l).1).ge,
                homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne l).2).ge]
          have hfilt_sum :
              (∑ m ∈ H.support,
                if m j = 0 then (0 : MvPolynomial σ ℂ) else
                  MvPolynomial.C (H.coeff m * (m j : ℂ)) *
                    (p j ^ (m j - 1) * q j ^ (d j - m j)) *
                    ∏ l ∈ Finset.univ.erase j, p l ^ m l * q l ^ (d l - m l)) =
              ∑ m ∈ H.support.filter (fun m ↦ m j ≠ 0),
                MvPolynomial.C (H.coeff m * (m j : ℂ)) *
                  (p j ^ (m j - 1) * q j ^ (d j - m j)) *
                  ∏ l ∈ Finset.univ.erase j, p l ^ m l * q l ^ (d l - m l) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hmj : m j = 0 <;> simp [hmj]
          rw [Finset.sum_congr rfl hterm_hom, hfilt_sum]
          refine Finset.sum_bij (fun m _ ↦ m - Finsupp.single j 1) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_filter] at hm
            have hmj : m j ≠ 0 := hm.2
            have hmj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv]
            let m' : Fin n →₀ ℕ := m - Finsupp.single j 1
            have hadd : m' + Finsupp.single j 1 = m := by
              ext i
              simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hi : j = i
              · subst hi; simp; omega
              · simp [hi]
            change H.coeff (m' + Finsupp.single j 1) * ((m' j : ℂ) + 1) ≠ 0
            rw [hadd]
            have hc1 : (m' j : ℂ) + 1 = (m j : ℂ) := by
              simp only [m', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]
              rw [Nat.cast_sub hmj1, Nat.cast_one, sub_add_cancel]
            rw [hc1]
            exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm.1) (by exact_mod_cast hmj)
          · intro m₁ hm₁ m₂ hm₂ heq
            rw [Finset.mem_filter] at hm₁ hm₂
            have h1 : 1 ≤ m₁ j := Nat.one_le_iff_ne_zero.mpr hm₁.2
            have h2 : 1 ≤ m₂ j := Nat.one_le_iff_ne_zero.mpr hm₂.2
            ext i
            have hi := congrArg (fun u : Fin n →₀ ℕ ↦ u i) heq
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hi
            by_cases hij : j = i
            · subst hij; simp at hi; omega
            · simpa [hij] using hi
          · intro m' hm'
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
            refine ⟨m' + Finsupp.single j 1, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'), ?_⟩
              simp
            · ext i
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              by_cases hij : j = i
              · subst hij; simp
              · simp [hij]
          · intro m hm
            rw [Finset.mem_filter] at hm
            have hmj : m j ≠ 0 := hm.2
            have hmj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
            let m' : Fin n →₀ ℕ := m - Finsupp.single j 1
            simp only [MvPolynomial.coeff_pderiv]
            have hadd : m' + Finsupp.single j 1 = m := by
              ext i
              simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hi : j = i
              · subst hi; simp; omega
              · simp [hi]
            have hc1 : (m' j : ℂ) + 1 = (m j : ℂ) := by
              simp only [m', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]
              rw [Nat.cast_sub hmj1, Nat.cast_one, sub_add_cancel]
            change MvPolynomial.C (H.coeff m * (m j : ℂ)) *
                (p j ^ (m j - 1) * q j ^ (d j - m j)) *
                ∏ l ∈ Finset.univ.erase j, p l ^ m l * q l ^ (d l - m l) =
              MvPolynomial.C (H.coeff (m' + Finsupp.single j 1) * ((m' j : ℂ) + 1)) *
                ∏ i : Fin n, p i ^ m' i * q i ^ (d' i - m' i)
            rw [hadd, hc1, mul_assoc]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ
              (fun i ↦ p i ^ m' i * q i ^ (d' i - m' i)) (Finset.mem_univ j)]
            congr 1
            · simp only [d', m', Function.update_self, Finsupp.tsub_apply, Finsupp.single_apply,
                ↓reduceIte]
              have hsub : d j - 1 - (m j - 1) = d j - m j := by have := hd_le m hm.1 j; omega
              rw [hsub]
            · refine Finset.prod_congr rfl fun l hl ↦ ?_
              have hlj : l ≠ j := Finset.ne_of_mem_erase hl
              simp [d', m', Function.update_of_ne hlj, Ne.symm hlj]
        rw [heq_hom]
        exact hcl_poly_ne
      have hCser_ne : Cser j ≠ 0 := fun h0 ↦ hCser_hom_ne (by rw [h0, homogPoly_zero])
      have hCser_ord : (Cser j).order.toNat = N₀ - a j := by
        have hle1 : N₀ - a j ≤ (Cser j).order.toNat := by
          rw [order_eq_coe_toNat hCser_ne] at hCser_le
          exact Nat.cast_le.mp hCser_le
        have hle2 : (Cser j).order.toNat ≤ N₀ - a j := by
          by_contra hlt
          push Not at hlt
          have hlt_enat : ((N₀ - a j : ℕ) : ℕ∞) < (Cser j).order := by
            rw [order_eq_coe_toNat hCser_ne]
            exact Nat.cast_lt.mpr hlt
          exact hCser_hom_ne (homogPoly_of_lt_order hlt_enat)
        omega
      -- Relate g j * jacMinor f' g' e = g'_j * Cser j * jacMinor f g e
      have hgj_A : g j * A j = taylorSeries Q'_j * Cser j := by
        have hdj_ne : d j ≠ 0 := by omega
        simp only [A, hdj_ne, ↓reduceIte, V, hg'_j]
        rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ g l ^ d l) (Finset.mem_univ j)]
        have hpow : g j * g j ^ (d j - 1) = g j ^ d j := by
          conv_rhs => rw [← Nat.sub_add_cancel hdj_pos, pow_succ']
        calc
          g j * ((∏ l ∈ Finset.univ.erase j, g l ^ d l) * g j ^ (d j - 1) * Cser j)
              = (g j * g j ^ (d j - 1)) * (∏ l ∈ Finset.univ.erase j, g l ^ d l) * Cser j := by
                ring
          _ = g j ^ d j * (∏ l ∈ Finset.univ.erase j, g l ^ d l) * Cser j := by rw [hpow]
      have hg'_j_ne : taylorSeries Q'_j ≠ 0 := by
        rw [hg'_j]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hfg_ne i).2
      have hmul_J : g j * jacMinor f' g' e = taylorSeries Q'_j * Cser j * jacMinor f g e := by
        rw [hJ'_eq, ← mul_assoc, hgj_A]
      have hJ'_ne : jacMinor f' g' e ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul_J
        exact mul_ne_zero (mul_ne_zero hg'_j_ne hCser_ne) hJ hmul_J.symm
      obtain ⟨hfg'_ne, hord'_le⟩ := ne_zero_and_order_bound_of_jacMinor_ne_zero hJ'_ne
      have hf'_j_ne : taylorSeries P'_j ≠ 0 := by
        have h := (hfg'_ne j).1
        simpa [f', P'] using h
      -- Show N₀ + 1 ≤ (taylorSeries P'_j).order.toNat
      have hf'_j_ord_ge : N₀ + 1 ≤ (taylorSeries P'_j).order.toNat := by
        have hle_N0 : (N₀ : ℕ∞) ≤ (taylorSeries P'_j).order := by
          rw [hf'_j]
          refine le_order_sum H.support fun m hm ↦ ?_
          have hterm_ord : (MvPowerSeries.C (H.coeff m) *
              ∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)).order = (N₀ : ℕ∞) := by
            have hC_ne : MvPowerSeries.C (H.coeff m) ≠ (0 : MvPowerSeries σ ℂ) := by
              intro h0
              have hc := congrArg (MvPowerSeries.coeff 0) h0
              rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero] at hc
              exact MvPolynomial.mem_support_iff.mp hm hc
            have hp_ne : (∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ ↦
                mul_ne_zero (pow_ne_zero _ (hfg_ne i).1) (pow_ne_zero _ (hfg_ne i).2)
            rw [order_eq_coe_toNat (mul_ne_zero hC_ne hp_ne),
              order_mul_toNat hC_ne hp_ne]
            have hC0 : (MvPowerSeries.C (H.coeff m) : MvPowerSeries σ ℂ).order.toNat = 0 := by
              have hle : (MvPowerSeries.C (H.coeff m) : MvPowerSeries σ ℂ).order ≤ 0 := by
                have hc : MvPowerSeries.coeff (0 : σ →₀ ℕ) (MvPowerSeries.C (H.coeff m)) ≠ 0 := by
                  rw [MvPowerSeries.coeff_zero_C]
                  exact MvPolynomial.mem_support_iff.mp hm
                simpa using MvPowerSeries.order_le hc
              simp [le_zero_iff.mp hle]
            rw [hC0, zero_add,
              order_prod_toNat _ fun i _ ↦
                mul_ne_zero (pow_ne_zero _ (hfg_ne i).1) (pow_ne_zero _ (hfg_ne i).2)]
            congr 1
            rw [← hdeg_m m hm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [order_mul_toNat (pow_ne_zero _ (hfg_ne i).1) (pow_ne_zero _ (hfg_ne i).2),
              order_pow_toNat (hfg_ne i).1, order_pow_toNat (hfg_ne i).2]
          exact hterm_ord.ge
        have hhom_N0 : homogPoly N₀ (taylorSeries P'_j) = 0 := by
          rw [hf'_j, homogPoly_sum]
          have hterm : ∀ m ∈ H.support,
              homogPoly N₀ (MvPowerSeries.C (H.coeff m) *
                ∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)) =
              MvPolynomial.C (H.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (d i - m i) := by
            intro m hm
            rw [homogPoly_C_mul, ← hdeg_m m hm]
            congr 1
            rw [homogPoly_prod_of_le_order Finset.univ fun i _ ↦ by
              rw [order_eq_coe_toNat (mul_ne_zero (pow_ne_zero _ (hfg_ne i).1)
                  (pow_ne_zero _ (hfg_ne i).2)),
                order_mul_toNat (pow_ne_zero _ (hfg_ne i).1) (pow_ne_zero _ (hfg_ne i).2),
                order_pow_toNat (hfg_ne i).1, order_pow_toNat (hfg_ne i).2]]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [homogPoly_mul_of_le_order
              (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne i).1),
                order_pow_toNat (hfg_ne i).1])
              (by rw [order_eq_coe_toNat (pow_ne_zero _ (hfg_ne i).2),
                order_pow_toNat (hfg_ne i).2]),
              homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne i).1).ge,
              homogPoly_pow_of_le_order (order_eq_coe_toNat (hfg_ne i).2).ge]
          rw [Finset.sum_congr rfl hterm]
          have hcl := cleared_poly_aeval p q hq_ne H d hd_le
          rw [hH_zero, mul_zero] at hcl
          exact IsFractionRing.injective (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
            (by rw [map_zero]; exact hcl.symm)
        have hge_nat : N₀ ≤ (taylorSeries P'_j).order.toNat := by
          rw [order_eq_coe_toNat hf'_j_ne] at hle_N0
          exact Nat.cast_le.mp hle_N0
        have hne_N0 : (taylorSeries P'_j).order.toNat ≠ N₀ := fun heq ↦
          homogPoly_order_ne_zero hf'_j_ne (by rw [heq, hhom_N0])
        omega
      -- Exact defect drop δ' < δ
      have hord_J_rel : b j + (jacMinor f' g' e).order.toNat =
          (taylorSeries Q'_j).order.toNat + (N₀ - a j) + (jacMinor f g e).order.toNat := by
        have h1 := congrArg (fun u : MvPowerSeries σ ℂ ↦ u.order.toNat) hmul_J
        rw [order_mul_toNat (hfg_ne j).2 hJ'_ne,
          order_mul_toNat (mul_ne_zero hg'_j_ne hCser_ne) hJ,
          order_mul_toNat hg'_j_ne hCser_ne, hCser_ord] at h1
        exact h1
      have hsum_rel :
          (∑ i : Fin n, ((f' i).order.toNat + (g' i).order.toNat)) + (a j + b j) =
          (∑ i : Fin n, (a i + b i)) +
            ((taylorSeries P'_j).order.toNat + (taylorSeries Q'_j).order.toNat) := by
        rw [← Finset.add_sum_erase Finset.univ
              (fun i ↦ (f' i).order.toNat + (g' i).order.toNat) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ a i + b i) (Finset.mem_univ j)]
        have her : (∑ i ∈ Finset.univ.erase j, ((f' i).order.toNat + (g' i).order.toNat)) =
            ∑ i ∈ Finset.univ.erase j, (a i + b i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [f', g', f, g, P', Q', a, b, Function.update_of_ne hij]
        have hj_eq : (f' j).order.toNat + (g' j).order.toNat =
            (taylorSeries P'_j).order.toNat + (taylorSeries Q'_j).order.toNat := by
          simp [f', g', P', Q']
        rw [her, hj_eq]
        ring
      let δ' : ℕ :=
        ((jacMinor f' g' e).order.toNat + n) -
          ∑ i : Fin n, ((f' i).order.toNat + (g' i).order.toNat)
      have hδ'_lt : δ' < δ := by
        have h1 : ∑ i : Fin n,
            ((taylorSeries (P i)).order.toNat + (taylorSeries (Q i)).order.toNat) =
            ∑ i : Fin n, (a i + b i) := rfl
        have h2 : (jacMinor (fun i ↦ taylorSeries (P i))
            (fun i ↦ taylorSeries (Q i)) e).order.toNat =
            (jacMinor f g e).order.toNat := rfl
        dsimp only [δ']
        rw [h1, h2] at hδ hord_le
        omega
      exact ih δ' hδ'_lt P' Q' e hP'_an hQ'_an hinv' hbr' hJ'_ne rfl

end ZiglinInduction

section MainZiglinTheorem

private lemma exists_det_ne_zero_of_linearIndependent {n : ℕ} {σ : Type*} [Finite σ]
    {M : Matrix (Fin n) σ ℂ} (hli : LinearIndependent ℂ (fun i : Fin n ↦ M i)) :
    ∃ e : Fin n → σ, Matrix.det (Matrix.of fun i l : Fin n ↦ M i (e l)) ≠ 0 := by
  classical
  have hcol_span : Submodule.span ℂ (Set.range fun k : σ ↦ fun i : Fin n ↦ M i k) = ⊤ := by
    by_contra hne
    have hex_not : ∃ v : Fin n → ℂ,
        v ∉ Submodule.span ℂ (Set.range fun k : σ ↦ fun i : Fin n ↦ M i k) := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun v _ ↦ hall v)
    obtain ⟨v, hv⟩ := hex_not
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_notMem hv
    let c : Fin n → ℂ := fun i ↦ φ (Pi.single i 1)
    have hφ_eq : ∀ w : Fin n → ℂ, φ w = ∑ i : Fin n, c i * w i := by
      intro w
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    have hc_zero : c = 0 := by
      rw [Fintype.linearIndependent_iff] at hli
      ext i
      refine hli c ?_ i
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmem : (fun i : Fin n ↦ M i k) ∈
          Submodule.span ℂ (Set.range fun k : σ ↦ fun i : Fin n ↦ M i k) :=
        Submodule.subset_span ⟨k, rfl⟩
      have h0 : φ (fun i : Fin n ↦ M i k) = 0 := LinearMap.mem_ker.mp (hφ_zero hmem)
      rwa [hφ_eq] at h0
    apply hφ_ne
    rw [hφ_eq, hc_zero]
    simp
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℂ (Set.range fun k : σ ↦ fun i : Fin n ↦ M i k)
  rw [hcol_span] at ht_span
  have hbasis := Module.Basis.mk ht_li (by simpa [Subtype.range_coe] using ht_span.ge)
  have hfin_t_fin : Finite t := ((Set.finite_range _).subset ht_sub).to_subtype
  have hfin_t : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = n := by
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eqv : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ l : Fin n, ∃ k : σ, (fun i : Fin n ↦ M i k) = (eqv l).1 := fun l ↦
    ht_sub (eqv l).2
  choose e he using hchoose
  refine ⟨e, ?_⟩
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l ↦ M i (e l)
  have hli_col : LinearIndependent ℂ (fun l : Fin n ↦ fun i : Fin n ↦ A i l) := by
    have hfun : (fun l : Fin n ↦ fun i : Fin n ↦ A i l) = fun l : Fin n ↦ (eqv l).1 := by
      ext l i
      exact congrFun (he l) i
    rw [hfun]
    exact ht_li.comp eqv eqv.injective
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rw [Fintype.linearIndependent_iff] at hli_col
  apply hv_ne
  ext l
  refine hli_col v ?_ l
  ext i
  have hi := congrFun hv_zero i
  simpa [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    using hi

/-- **Ziglin's Lemma for Complex-Meromorphic Liouville Families**: if $(F_0, \dots, F_{n-1})$ is a
complex-meromorphic Liouville family for $(H, D)$ with regular locus $R$ and independence locus
$W$, and $\{\Psi_w\}_{w \in \iota}$ is a family of local diffeomorphisms fixing a basepoint
$z_0 \in D$ with symplectic linearizations $M_w \in \mathrm{Sp}_{2n}(\mathbb{C})$ preserving each
$F_i$ on $R$ near $z_0$, then the generated monodromy subgroup
$\langle M_w \rangle \le \mathrm{Sp}_{2n}(\mathbb{C})$ is virtually abelian. -/
theorem virtuallyAbelian_of_meromorphicLiouville_monodromy
    {n : ℕ} [NeZero n] {ι : Type*}
    {H : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {D R W : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    (hL : IsMeromorphicLiouvilleFamily H D F R W)
    {z₀ : (Fin n → ℂ) × (Fin n → ℂ)} (hz₀ : z₀ ∈ D)
    {Ψ : ι → ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ))}
    {M : ι → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hM : ∀ w, IsSymplecticMatrix (M w))
    (hΨ0 : ∀ w, Ψ w z₀ = z₀)
    (hΨd : ∀ w, HasStrictFDerivAt (Ψ w) (matToPhaseCLM (M w)) z₀)
    (hΨinv : ∀ w i, ∀ᶠ z in 𝓝 z₀, z ∈ R → Ψ w z ∈ R → F i (Ψ w z) = F i z) :
    ∃ A : Subgroup (Subgroup.closure (Set.range fun w ↦ (hM w).toGL)),
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Finite ((Subgroup.closure (Set.range fun w ↦ (hM w).toGL)) ⧸ A) := by
  let σ := Fin n ⊕ Fin n
  let Phase := (Fin n → ℂ) × (Fin n → ℂ)
  -- Choose common analytic meromorphic representations on an open ball B around z₀
  have hrep : ∀ i : Fin n, ∃ (U : Set Phase) (P₀ Q₀ : Phase → ℂ),
      IsOpen U ∧ z₀ ∈ U ∧ U ⊆ D ∧ AnalyticOnNhd ℂ P₀ U ∧ AnalyticOnNhd ℂ Q₀ U ∧
      ∀ z ∈ U ∩ R, Q₀ z ≠ 0 ∧ Q₀ z * F i z = P₀ z :=
    fun i ↦ (hL.meromorphicOn i).2.2.2.2 z₀ hz₀
  choose U_i P₀ Q₀ hU_open hU_mem hU_sub hP₀_an hQ₀_an hPQ_rel using hrep
  let U : Set Phase := ⋂ i : Fin n, U_i i
  have hU_isOpen : IsOpen U := isOpen_iInter_of_finite hU_open
  have hz₀_U : z₀ ∈ U := Set.mem_iInter.mpr hU_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_isOpen z₀ hz₀_U
  let B : Set Phase := Metric.ball z₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hz₀_B : z₀ ∈ B := Metric.mem_ball_self hr_pos
  have hB_sub_U : ∀ i : Fin n, B ⊆ U_i i := fun i ↦ hr_sub.trans (Set.iInter_subset U_i i)
  have hB_sub_D : B ⊆ D := (hB_sub_U 0).trans (hU_sub 0)
  have hR_open : IsOpen R := (hL.meromorphicOn 0).isOpen_regularLocus
  have hD_clR : D ⊆ closure R := (hL.meromorphicOn 0).subset_closure
  -- Change coordinates to σ → ℂ centered at z₀
  let toPhase : (σ → ℂ) → Phase := fun x ↦ z₀ + (phaseEquiv n).symm x
  let fromPhase : Phase → (σ → ℂ) := fun z ↦ phaseEquiv n (z - z₀)
  let ψ : ι → (σ → ℂ) → (σ → ℂ) := fun w x ↦ fromPhase (Ψ w (toPhase x))
  let P : Fin n → (σ → ℂ) → ℂ := fun i x ↦ P₀ i (toPhase x)
  let Q : Fin n → (σ → ℂ) → ℂ := fun i x ↦ Q₀ i (toPhase x)
  have htoPhase0 : toPhase 0 = z₀ := by
    ext i <;> simp [toPhase, phaseEquiv_symm_apply]
  have htoPhase_an : AnalyticAt ℂ toPhase 0 :=
    analyticAt_const.add ((phaseEquiv n).symm.toContinuousLinearMap.analyticAt 0)
  have htoPhase_fd : ∀ x : σ → ℂ, HasFDerivAt toPhase (phaseEquiv n).symm.toContinuousLinearMap x :=
    fun x ↦ by
      have h : HasFDerivAt toPhase
          ((0 : (σ → ℂ) →L[ℂ] Phase) + (phaseEquiv n).symm.toContinuousLinearMap) x :=
        (hasFDerivAt_const z₀ x).add (phaseEquiv n).symm.toContinuousLinearMap.hasFDerivAt
      rwa [zero_add] at h
  have hψ0 : ∀ w, ψ w 0 = 0 := fun w ↦ by
    simp [ψ, htoPhase0, hΨ0 w, fromPhase]
  have hψd : ∀ w, HasFDerivAt (ψ w) (Matrix.mulVecLin (M w)).toContinuousLinearMap 0 := by
    intro w
    have h2 : HasFDerivAt (Ψ w) (matToPhaseCLM (M w)) (toPhase 0) := by
      rw [htoPhase0]
      exact (hΨd w).hasFDerivAt
    have h3 : HasFDerivAt (fun x ↦ Ψ w (toPhase x))
        ((matToPhaseCLM (M w)).comp (phaseEquiv n).symm.toContinuousLinearMap) 0 :=
      h2.comp 0 (htoPhase_fd 0)
    have h4 : HasFDerivAt (ψ w)
        ((phaseEquiv n).toContinuousLinearMap.comp
          ((matToPhaseCLM (M w)).comp (phaseEquiv n).symm.toContinuousLinearMap)) 0 :=
      (phaseEquiv n).toContinuousLinearMap.hasFDerivAt.comp 0 (h3.sub_const z₀)
    convert h4 using 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, matToPhaseCLM_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hP_an : ∀ i, AnalyticAt ℂ (P i) 0 := fun i ↦
    (by rw [htoPhase0]; exact hP₀_an i z₀ (hB_sub_U i hz₀_B) :
      AnalyticAt ℂ (P₀ i) (toPhase 0)).comp htoPhase_an
  have hQ_an : ∀ i, AnalyticAt ℂ (Q i) 0 := fun i ↦
    (by rw [htoPhase0]; exact hQ₀_an i z₀ (hB_sub_U i hz₀_B) :
      AnalyticAt ℂ (Q₀ i) (toPhase 0)).comp htoPhase_an
  -- Density extension of P_i(Ψ_w z) Q_i(z) = P_i(z) Q_i(Ψ_w z) around z₀
  have hinv : ∀ w i, ∀ᶠ x in 𝓝 0, P i (ψ w x) * Q i x = P i x * Q i (ψ w x) := by
    intro w i
    have hstrict : HasStrictFDerivAt (Ψ w) (glToPhaseCLE (hM w).toGL : Phase →L[ℂ] Phase) z₀ := by
      simpa [glToPhaseCLE_toCLM, IsSymplecticMatrix.toGL_val] using hΨd w
    let φ := hstrict.toOpenPartialHomeomorph (Ψ w)
    have hφ_src : z₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hφ_coe : ∀ z, φ z = Ψ w z := fun _ ↦ rfl
    have hΨ_cont_z₀ : ContinuousAt (Ψ w) z₀ := (hΨd w).continuousAt
    have hpre_B : (Ψ w) ⁻¹' B ∈ 𝓝 z₀ :=
      hΨ_cont_z₀.preimage_mem_nhds (hB_open.mem_nhds (by simpa [hΨ0 w] using hz₀_B))
    have hnhds : (B ∩ φ.source ∩ (Ψ w) ⁻¹' B ∩
        {z | z ∈ R → Ψ w z ∈ R → F i (Ψ w z) = F i z}) ∈ 𝓝 z₀ :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hB_open.mem_nhds hz₀_B)
        (φ.open_source.mem_nhds hφ_src)) hpre_B) (hΨinv w i)
    obtain ⟨V, hV_sub, hV_open, hz₀_V⟩ := mem_nhds_iff.mp hnhds
    have hV_eq : ∀ z ∈ V, P₀ i (Ψ w z) * Q₀ i z = P₀ i z * Q₀ i (Ψ w z) := by
      let gdiff : Phase → ℂ := fun z ↦ P₀ i (Ψ w z) * Q₀ i z - P₀ i z * Q₀ i (Ψ w z)
      have hg_cont : ContinuousOn gdiff V := by
        have hP_c : ContinuousOn (P₀ i) B :=
          (hP₀_an i).continuousOn.mono (hB_sub_U i)
        have hQ_c : ContinuousOn (Q₀ i) B :=
          (hQ₀_an i).continuousOn.mono (hB_sub_U i)
        have hΨ_c : ContinuousOn (Ψ w) V :=
          φ.continuousOn.mono fun z hz ↦ (hV_sub hz).1.1.2
        have hV_B : V ⊆ B := fun z hz ↦ (hV_sub hz).1.1.1
        have hV_preB : Set.MapsTo (Ψ w) V B := fun z hz ↦ (hV_sub hz).1.2
        exact ((hP_c.comp hΨ_c hV_preB).mul (hQ_c.mono hV_B)).sub
          ((hP_c.mono hV_B).mul (hQ_c.comp hΨ_c hV_preB))
      intro z hz
      apply sub_eq_zero.mp
      by_contra hne
      have hopen_nz : IsOpen (V ∩ {y | gdiff y ≠ 0}) :=
        hg_cont.isOpen_inter_preimage hV_open isOpen_ne
      have hz_nz : z ∈ V ∩ {y | gdiff y ≠ 0} := ⟨hz, hne⟩
      have hsub_clR : V ∩ {y | gdiff y ≠ 0} ⊆ closure R :=
        fun y hy ↦ hD_clR (hB_sub_D (hV_sub hy.1).1.1.1)
      obtain ⟨y₁, hy₁_mem, hy₁_R⟩ := mem_closure_iff.mp (hsub_clR hz_nz) _ hopen_nz hz_nz
      let O₁ := (V ∩ {y | gdiff y ≠ 0}) ∩ R
      have hO₁_open : IsOpen O₁ := hopen_nz.inter hR_open
      have hO₁_sub : O₁ ⊆ φ.source := fun y hy ↦ (hV_sub hy.1.1).1.1.2
      have hIm_open : IsOpen (Ψ w '' O₁) := by
        simpa only [hφ_coe] using φ.isOpen_image_of_subset_source hO₁_open hO₁_sub
      have hy₁_im : Ψ w y₁ ∈ Ψ w '' O₁ := ⟨y₁, ⟨hy₁_mem, hy₁_R⟩, rfl⟩
      have hy₁_clR : Ψ w y₁ ∈ closure R := hD_clR (hB_sub_D (hV_sub hy₁_mem.1).1.2)
      obtain ⟨y₂, hy₂_im, hy₂_R⟩ := mem_closure_iff.mp hy₁_clR _ hIm_open hy₁_im
      obtain ⟨y, ⟨⟨hy_V, hy_nz⟩, hy_R⟩, rfl⟩ := hy₂_im
      have h1 := hPQ_rel i y ⟨hB_sub_U i (hV_sub hy_V).1.1.1, hy_R⟩
      have h2 := hPQ_rel i (Ψ w y) ⟨hB_sub_U i (hV_sub hy_V).1.2, hy₂_R⟩
      have hF_eq : F i (Ψ w y) = F i y := (hV_sub hy_V).2 hy_R hy₂_R
      apply hy_nz
      dsimp [gdiff]
      rw [← h1.2, ← h2.2, hF_eq]
      ring
    have htoPhase_cont : ContinuousAt toPhase 0 := htoPhase_an.continuousAt
    have hpre_V : toPhase ⁻¹' V ∈ 𝓝 (0 : σ → ℂ) :=
      htoPhase_cont.preimage_mem_nhds (hV_open.mem_nhds (by simpa [htoPhase0] using hz₀_V))
    filter_upwards [hpre_V] with x hx
    have hψ_eq : toPhase (ψ w x) = Ψ w (toPhase x) := by
      ext j <;> simp [ψ, toPhase, fromPhase]
    simpa [P, Q, hψ_eq] using hV_eq (toPhase x) hx
  -- Relate derivatives of P_i, Q_i to derivatives of P₀_i, Q₀_i and F_i
  have hderiv_PQ : ∀ i : Fin n, ∀ x : σ → ℂ, toPhase x ∈ B → ∀ k : σ,
      fderiv ℂ (P i) x (Pi.single k 1) =
        fderiv ℂ (P₀ i) (toPhase x) ((phaseEquiv n).symm (Pi.single k 1)) ∧
      fderiv ℂ (Q i) x (Pi.single k 1) =
        fderiv ℂ (Q₀ i) (toPhase x) ((phaseEquiv n).symm (Pi.single k 1)) := by
    intro i x hx k
    have hP0_d := (hP₀_an i (toPhase x) (hB_sub_U i hx)).differentiableAt.hasFDerivAt
    have hQ0_d := (hQ₀_an i (toPhase x) (hB_sub_U i hx)).differentiableAt.hasFDerivAt
    have hPd : HasFDerivAt (P i)
        ((fderiv ℂ (P₀ i) (toPhase x)).comp (phaseEquiv n).symm.toContinuousLinearMap) x :=
      hP0_d.comp x (htoPhase_fd x)
    have hQd : HasFDerivAt (Q i)
        ((fderiv ℂ (Q₀ i) (toPhase x)).comp (phaseEquiv n).symm.toContinuousLinearMap) x :=
      hQ0_d.comp x (htoPhase_fd x)
    exact ⟨by rw [hPd.fderiv]; rfl, by rw [hQd.fderiv]; rfl⟩
  have hgrad_rel : ∀ i : Fin n, ∀ z ∈ B ∩ R, ∀ v : Phase,
      Q₀ i z * fderiv ℂ (P₀ i) z v - P₀ i z * fderiv ℂ (Q₀ i) z v =
        Q₀ i z ^ 2 * fderiv ℂ (F i) z v := by
    intro i z ⟨hzB, hzR⟩ v
    have heq : (fun y ↦ Q₀ i y * F i y) =ᶠ[𝓝 z] P₀ i := by
      filter_upwards [(hB_open.inter hR_open).mem_nhds ⟨hzB, hzR⟩] with y hy
      exact (hPQ_rel i y ⟨hB_sub_U i hy.1, hy.2⟩).2
    have hQd := (hQ₀_an i z (hB_sub_U i hzB)).differentiableAt.hasFDerivAt
    have hFd := ((hL.meromorphicOn i).analyticOnNhd z hzR).differentiableAt.hasFDerivAt
    have hPd := (hQd.mul hFd).congr_of_eventuallyEq heq.symm
    have hP_fderiv : fderiv ℂ (P₀ i) z v =
        Q₀ i z * fderiv ℂ (F i) z v + fderiv ℂ (Q₀ i) z v * F i z := by
      have h1 := congrArg (fun L : Phase →L[ℂ] ℂ ↦ L v) hPd.fderiv
      simpa [add_apply, smul_apply, smul_eq_mul, mul_comm] using h1
    have hPQz := (hPQ_rel i z ⟨hB_sub_U i hzB, hzR⟩).2
    rw [hP_fderiv, ← hPQz]
    ring
  -- Poisson bracket of Taylor series vanishes identically
  let grad₀ : Fin n → Phase → σ → ℂ := fun i z k ↦
    Q₀ i z * fderiv ℂ (P₀ i) z ((phaseEquiv n).symm (Pi.single k 1)) -
      P₀ i z * fderiv ℂ (Q₀ i) z ((phaseEquiv n).symm (Pi.single k 1))
  have hgrad₀_an : ∀ i k, AnalyticOnNhd ℂ (fun z ↦ grad₀ i z k) B := by
    intro i k z hz
    have hP_z := hP₀_an i z (hB_sub_U i hz)
    have hQ_z := hQ₀_an i z (hB_sub_U i hz)
    let ev : (Phase →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((phaseEquiv n).symm (Pi.single k (1 : ℂ)))
    have hdP : AnalyticAt ℂ (fun y ↦ fderiv ℂ (P₀ i) y ((phaseEquiv n).symm (Pi.single k 1))) z :=
      (ev.analyticAt _).comp hP_z.fderiv
    have hdQ : AnalyticAt ℂ (fun y ↦ fderiv ℂ (Q₀ i) y ((phaseEquiv n).symm (Pi.single k 1))) z :=
      (ev.analyticAt _).comp hQ_z.fderiv
    exact (hQ_z.mul hdP).sub (hP_z.mul hdQ)
  have hgrad_x : ∀ i k,
      taylorSeries (fun x ↦ grad₀ i (toPhase x) k) =
        serRationalGrad (taylorSeries (P i)) (taylorSeries (Q i)) k := by
    intro i k
    have hev : (fun x ↦ grad₀ i (toPhase x) k) =ᶠ[𝓝 0]
        (fun x ↦ Q i x * fderiv ℂ (P i) x (Pi.single k 1) -
          P i x * fderiv ℂ (Q i) x (Pi.single k 1)) := by
      have hpre : toPhase ⁻¹' B ∈ 𝓝 (0 : σ → ℂ) :=
        htoPhase_an.continuousAt.preimage_mem_nhds
          (hB_open.mem_nhds (by simpa [htoPhase0] using hz₀_B))
      filter_upwards [hpre] with x hx
      have hd := hderiv_PQ i x hx k
      simp [grad₀, P, Q, hd.1, hd.2]
    rw [taylorSeries_congr hev]
    let ev : ((σ → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))
    have hdP : AnalyticAt ℂ (fun x ↦ fderiv ℂ (P i) x (Pi.single k 1)) 0 :=
      (ev.analyticAt _).comp (hP_an i).fderiv
    have hdQ : AnalyticAt ℂ (fun x ↦ fderiv ℂ (Q i) x (Pi.single k 1)) 0 :=
      (ev.analyticAt _).comp (hQ_an i).fderiv
    have hQP_an : AnalyticAt ℂ (fun x ↦ Q i x * fderiv ℂ (P i) x (Pi.single k 1)) 0 :=
      (hQ_an i).mul hdP
    have hPQ_an : AnalyticAt ℂ (fun x ↦ P i x * fderiv ℂ (Q i) x (Pi.single k 1)) 0 :=
      (hP_an i).mul hdQ
    rw [taylorSeries_sub hQP_an hPQ_an,
      taylorSeries_mul (hQ_an i) hdP, taylorSeries_mul (hP_an i) hdQ,
      taylorSeries_pderiv (hP_an i) k, taylorSeries_pderiv (hQ_an i) k, serRationalGrad_apply]
  have hbr : ∀ i j : Fin n,
      serRationalBracket (taylorSeries (P i)) (taylorSeries (Q i))
        (taylorSeries (P j)) (taylorSeries (Q j)) = 0 := by
    intro i j
    let brFun : Phase → ℂ := fun z ↦
      ∑ l : Fin n, (grad₀ i z (Sum.inr l) * grad₀ j z (Sum.inl l) -
        grad₀ i z (Sum.inl l) * grad₀ j z (Sum.inr l))
    have hbr_an : AnalyticOnNhd ℂ brFun B := fun z hz ↦
      Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
        ((hgrad₀_an i (Sum.inr l) z hz).mul (hgrad₀_an j (Sum.inl l) z hz)).sub
          ((hgrad₀_an i (Sum.inl l) z hz).mul (hgrad₀_an j (Sum.inr l) z hz))
    have hbr_zero_B : ∀ z ∈ B, brFun z = 0 := by
      intro z hz
      by_contra hne
      have hopen_nz : IsOpen (B ∩ brFun ⁻¹' {c : ℂ | c ≠ 0}) :=
        hbr_an.continuousOn.isOpen_inter_preimage hB_open isOpen_ne
      obtain ⟨y, hy_mem, hy_R⟩ :=
        mem_closure_iff.mp (hD_clR (hB_sub_D hz)) _ hopen_nz ⟨hz, hne⟩
      apply hy_mem.2
      have hval : brFun y = Q₀ i y ^ 2 * Q₀ j y ^ 2 * complexPoissonBracket (F i) (F j) y := by
        dsimp only [brFun, grad₀]
        rw [complexPoissonBracket_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [phaseEquiv_symm_single_inr, phaseEquiv_symm_single_inl,
          hgrad_rel i y ⟨hy_mem.1, hy_R⟩, hgrad_rel j y ⟨hy_mem.1, hy_R⟩,
          hgrad_rel i y ⟨hy_mem.1, hy_R⟩, hgrad_rel j y ⟨hy_mem.1, hy_R⟩]
        ring
      rw [hval, hL.poissonBracket_eq_zero i j y hy_R, mul_zero]
    have hts : taylorSeries (fun x ↦ brFun (toPhase x)) =
        serRationalBracket (taylorSeries (P i)) (taylorSeries (Q i))
          (taylorSeries (P j)) (taylorSeries (Q j)) := by
      dsimp only [brFun]
      rw [serRationalBracket_apply]
      have hcomp_an : ∀ u k, AnalyticAt ℂ (fun x ↦ grad₀ u (toPhase x) k) 0 := fun u k ↦
        (by rw [htoPhase0]; exact hgrad₀_an u k z₀ hz₀_B :
          AnalyticAt ℂ (fun z ↦ grad₀ u z k) (toPhase 0)).comp htoPhase_an
      have hm1_an : ∀ l : Fin n, AnalyticAt ℂ
          (fun x ↦ grad₀ i (toPhase x) (Sum.inr l) * grad₀ j (toPhase x) (Sum.inl l)) 0 :=
        fun l ↦ (hcomp_an i (Sum.inr l)).mul (hcomp_an j (Sum.inl l))
      have hm2_an : ∀ l : Fin n, AnalyticAt ℂ
          (fun x ↦ grad₀ i (toPhase x) (Sum.inl l) * grad₀ j (toPhase x) (Sum.inr l)) 0 :=
        fun l ↦ (hcomp_an i (Sum.inl l)).mul (hcomp_an j (Sum.inr l))
      have hsub_an : ∀ l : Fin n, AnalyticAt ℂ
          (fun x ↦ grad₀ i (toPhase x) (Sum.inr l) * grad₀ j (toPhase x) (Sum.inl l) -
            grad₀ i (toPhase x) (Sum.inl l) * grad₀ j (toPhase x) (Sum.inr l)) 0 :=
        fun l ↦ (hm1_an l).sub (hm2_an l)
      rw [taylorSeries_sum Finset.univ fun l _ ↦ hsub_an l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [taylorSeries_sub (hm1_an l) (hm2_an l),
        taylorSeries_mul (hcomp_an i (Sum.inr l)) (hcomp_an j (Sum.inl l)),
        taylorSeries_mul (hcomp_an i (Sum.inl l)) (hcomp_an j (Sum.inr l)),
        hgrad_x, hgrad_x, hgrad_x, hgrad_x]
    have hbr_comp : AnalyticAt ℂ (fun x ↦ brFun (toPhase x)) 0 :=
      (by rw [htoPhase0]; exact hbr_an z₀ hz₀_B : AnalyticAt ℂ brFun (toPhase 0)).comp htoPhase_an
    rw [← hts, taylorSeries_eq_zero_iff hbr_comp]
    have hpre : toPhase ⁻¹' B ∈ 𝓝 (0 : σ → ℂ) :=
      htoPhase_an.continuousAt.preimage_mem_nhds
        (hB_open.mem_nhds (by simpa [htoPhase0] using hz₀_B))
    filter_upwards [hpre] with x hx
    exact hbr_zero_B (toPhase x) hx
  -- Choose an n × n Jacobian minor that is nonzero at a point z₁ ∈ B ∩ W
  obtain ⟨z₁, hz₁_B, hz₁_W⟩ :=
    mem_closure_iff.mp (hL.subset_closure_indepLocus hz₀) B hB_open hz₀_B
  have hz₁_R : z₁ ∈ R := hL.subset_regularLocus hz₁_W
  have hQ₁_ne : ∀ i : Fin n, Q₀ i z₁ ≠ 0 := fun i ↦
    (hPQ_rel i z₁ ⟨hB_sub_U i hz₁_B, hz₁_R⟩).1
  have hli_grad : LinearIndependent ℂ (fun i : Fin n ↦ fun k : σ ↦ grad₀ i z₁ k) := by
    have hli_F := hL.linearIndependent_fderiv z₁ hz₁_W
    rw [Fintype.linearIndependent_iff] at hli_F ⊢
    intro c hc i
    have hcomb : ∑ l : Fin n, (c l * Q₀ l z₁ ^ 2) • fderiv ℂ (F l) z₁ = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = ∑ k : σ, phaseEquiv n v k • (phaseEquiv n).symm (Pi.single k (1 : ℂ)) := by
        apply (phaseEquiv n).injective
        ext k
        simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [zero_apply]
      conv_lhs => rw [hv]
      simp only [sum_apply, smul_apply, smul_eq_mul, map_sum, map_smul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      have hinner : (∑ l : Fin n, c l * Q₀ l z₁ ^ 2 *
          fderiv ℂ (F l) z₁ ((phaseEquiv n).symm (Pi.single k 1))) =
          ∑ l : Fin n, c l * grad₀ l z₁ k := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hrel := hgrad_rel l z₁ ⟨hz₁_B, hz₁_R⟩ ((phaseEquiv n).symm (Pi.single k 1))
        dsimp only [grad₀]
        rw [hrel]
        ring
      rw [hinner, hk, mul_zero]
    have h0 := hli_F (fun l ↦ c l * Q₀ l z₁ ^ 2) hcomb i
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (hQ₁_ne i))
  obtain ⟨e, he_det⟩ :=
    exists_det_ne_zero_of_linearIndependent (M := Matrix.of (fun i k ↦ grad₀ i z₁ k)) hli_grad
  let Jfun : Phase → ℂ := fun z ↦ Matrix.det (Matrix.of fun i l : Fin n ↦ grad₀ i z (e l))
  have hJfun_an : AnalyticOnNhd ℂ Jfun B := fun z hz ↦ by
    have heq : Jfun = fun y ↦ ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin n, grad₀ (τ i) y (e i) := by
      ext y
      simp only [Jfun, Matrix.det_apply', Matrix.of_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun τ _ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
        hgrad₀_an (τ i) (e i) z hz)
  have hJfun_not_ev0 : ¬ Jfun =ᶠ[𝓝 z₀] 0 := by
    intro hev
    have hzero_B := hJfun_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z₀ r).isPreconnected hz₀_B hev
    exact he_det (hzero_B hz₁_B)
  have hJ_ts : taylorSeries (fun x ↦ Jfun (toPhase x)) =
      jacMinor (fun i ↦ taylorSeries (P i)) (fun i ↦ taylorSeries (Q i)) e := by
    have heq : (fun x ↦ Jfun (toPhase x)) = fun x ↦ ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin n, grad₀ (τ i) (toPhase x) (e i) := by
      ext x
      simp only [Jfun, Matrix.det_apply', Matrix.of_apply]
    rw [heq]
    have hcomp_an : ∀ u k, AnalyticAt ℂ (fun x ↦ grad₀ u (toPhase x) k) 0 := fun u k ↦
      (by rw [htoPhase0]; exact hgrad₀_an u k z₀ hz₀_B :
        AnalyticAt ℂ (fun z ↦ grad₀ u z k) (toPhase 0)).comp htoPhase_an
    have hprod_an : ∀ τ : Equiv.Perm (Fin n),
        AnalyticAt ℂ (fun x ↦ ∏ i : Fin n, grad₀ (τ i) (toPhase x) (e i)) 0 := fun τ ↦
      Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hcomp_an (τ i) (e i)
    have hterm_an : ∀ τ : Equiv.Perm (Fin n),
        AnalyticAt ℂ (fun x ↦ ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin n, grad₀ (τ i) (toPhase x) (e i)) 0 := fun τ ↦
      analyticAt_const.mul (hprod_an τ)
    rw [taylorSeries_sum Finset.univ fun τ _ ↦ hterm_an τ]
    rw [jacMinor_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [taylorSeries_mul analyticAt_const (hprod_an τ),
      taylorSeries_const, taylorSeries_prod Finset.univ fun i _ ↦ hcomp_an (τ i) (e i)]
    simp only [Matrix.of_apply, hgrad_x, map_intCast]
  have hJ_ne : jacMinor (fun i ↦ taylorSeries (P i)) (fun i ↦ taylorSeries (Q i)) e ≠ 0 := by
    rw [← hJ_ts]
    intro h0
    have hJ_comp : AnalyticAt ℂ (fun x ↦ Jfun (toPhase x)) 0 :=
      (by rw [htoPhase0]; exact hJfun_an z₀ hz₀_B : AnalyticAt ℂ Jfun (toPhase 0)).comp htoPhase_an
    have hev0 := (taylorSeries_eq_zero_iff hJ_comp).mp h0
    apply hJfun_not_ev0
    have hfrom_cont : ContinuousAt fromPhase z₀ :=
      (phaseEquiv n).continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have hfrom0 : fromPhase z₀ = 0 := by simp [fromPhase]
    have hpre := hfrom_cont.preimage_mem_nhds (by rw [hfrom0]; exact hev0)
    filter_upwards [hpre] with z hz
    have htf : toPhase (fromPhase z) = z := by
      ext j <;> simp [toPhase, fromPhase]
    change Jfun (toPhase (fromPhase z)) = 0 at hz
    rwa [htf] at hz
  exact ziglin_strong_induction hM hψ0 hψd _ P Q e hP_an hQ_an hinv hbr hJ_ne rfl

end MainZiglinTheorem

end Dynamics
