module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.SUnitApproximation.PseudoPisot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Affine
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Height.SInteger

/-!
# Single-Place Linear Form Bound for Conjugate $S$-Units and Galois Embedding Helpers

This module establishes Corvaja and Zannier's single-place linear-form bound for Galois
conjugates of $S$-units in a number field, proved by induction on the number of summands via the
Schmidt Subspace Theorem and the finiteness of nondegenerate projectivized $S$-unit hyperplane
solutions, together with supporting finite-place and real height bounds, Galois-closure
existence, integral-basis embedding-matrix construction, and fixed-multiplier Diophantine
finiteness lemmas. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.NumberField.finite_setOf_norm_sum_galois_le_const_mul`: finiteness of elements $u$ in
  a finitely generated subgroup $\Gamma \le L^\times$ of a number field $L$ whose nondegenerate
  Galois conjugate linear combination $\sum_{i=1}^m a_i \tau_i(u)$ has complex modulus at most
  $C (\max_i |\tau_i(u)|) H(u)^{-\varepsilon}$ at a complex embedding.
- `PaperLib.NumberField.finite_setOf_norm_sum_galois_lt`: strict-inequality form ($C = 1$) of
  `PaperLib.NumberField.finite_setOf_norm_sum_galois_le_const_mul`.
- `PaperLib.IntermediateField.finite_setOf_norm_sum_galois_lt`: specialization to a
  finite-dimensional intermediate field $L \subset \mathbb{C}$.
- `PaperLib.NumberField.finitePlace_apply_le_absMulHeight₁_pow`: upper bound on any finite place
  valuation $v(z)$ in terms of $H(z)^{[L : \mathbb{Q}]}$.
- `PaperLib.Real.finite_int_distInt_mul_lt`: finiteness of nonzero integers $q$ with
  $0 < \|q \xi\|_{\mathbb{Z}} < |q|^{-1 - \varepsilon}$ for a fixed real algebraic $\xi$.
- `PaperLib.IntermediateField.abs_le_absMulHeight₁_pow`: upper bound
  $|x| \le H(x)^{[F : \mathbb{Q}]}$ for elements $x$ of a finite intermediate field $F \le
  \mathbb{R}$.
- `PaperLib.IntermediateField.exists_galois_closure_of_finiteDimensional`,
  `PaperLib.IntermediateField.exists_embeddings_matrix_and_extensions`: finite Galois closure in
  $\mathbb{C}$, invertible integral-basis embedding matrix, trace/norm conjugate expansions,
  linear independence of option-indexed embedding forms, and non-pseudo-Pisot conjugate criterion.

## References

- P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic number:
  Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004), 175–191,
  `doi:10.1007/bf02392563`.
- H. P. Schlickewei, *The $p$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. **29** (1977),
  267–270, `doi:10.1007/bf01220404`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001,
  `doi:10.1017/cbo9780511542879`, `ISBN 9780521846158`.
- J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University
  Press, 2015, `doi:10.1017/cbo9781316160749`, `ISBN 9781316160749`.
-/

public section

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField Polynomial
open PaperLib.DiophantineApproximation
open scoped IntermediateField NumberField

section GaloisLinearFormHelpers

private lemma finitePlace_val_ne_infinitePlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (w : InfinitePlace K) : v.1 ≠ w.1 := fun heq ↦ by
  have h2 : v.1 (2 : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show w (2 : K) = 2 by simpa using w.map_natCast 2]

private lemma exists_finset_galois_sUnit_of_fg {L : Type*} [Field L] [NumberField L]
    {Γ : Subgroup Lˣ} (hΓ : Γ.FG) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)),
      ∀ u ∈ Γ, ∀ σ : L ≃ₐ[ℚ] L,
        Units.map σ.toMonoidHom u ∈ (S : Set (HeightOneSpectrum (𝓞 L))).unit L := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (Subgroup.fg_iff Γ).mp hΓ
  have hsupp (x : Lˣ) : {v : HeightOneSpectrum (𝓞 L) | FinitePlace.mk v (x : L) ≠ 1}.Finite :=
    ((FinitePlace.hasFiniteMulSupport x.ne_zero).preimage
      (FinitePlace.equivHeightOneSpectrum (K := L)).symm.injective.injOn).subset
      fun v hv ↦ by simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using hv
  let S : Finset (HeightOneSpectrum (𝓞 L)) :=
    (hGfin.toFinset ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).biUnion
      fun p ↦ (hsupp (Units.map p.2.toMonoidHom p.1)).toFinset
  refine ⟨S, ?_⟩
  have hle : Γ ≤ ⨅ σ : L ≃ₐ[ℚ] L,
      ((S : Set (HeightOneSpectrum (𝓞 L))).unit L).comap (Units.map σ.toMonoidHom) := by
    rw [← hG, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_iInf]
    intro σ
    rw [Subgroup.mem_comap, Set.mem_unit_iff_finitePlace]
    intro v hv
    by_contra hne
    exact hv (Finset.mem_biUnion.mpr ⟨(g, σ),
      Finset.mem_product.mpr ⟨hGfin.mem_toFinset.mpr hg, Finset.mem_univ σ⟩,
      (hsupp _).mem_toFinset.mpr hne⟩)
  intro u hu σ
  exact Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp (hle hu) σ)

private lemma linearIndependent_update_sum_linearComb {K : Type*} [Field K] {m : ℕ}
    (i₀ : Fin m) {a : Fin m → K} (ha : a i₀ ≠ 0) :
    LinearIndependent K
      (Function.update (fun i : Fin m ↦ LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) i) i₀
        (∑ j : Fin m, a j • LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) j)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  let f := Function.update (fun j : Fin m ↦ LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) j) i₀
    (∑ j : Fin m, a j • LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) j)
  have hci₀ : c i₀ = 0 := by
    have h := LinearMap.congr_fun hc (Pi.single i₀ (1 : K))
    rw [LinearMap.sum_apply, LinearMap.zero_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h
    have hi₀_term : (c i₀ • f i₀) (Pi.single i₀ 1) = c i₀ * a i₀ := by
      simp [f, Pi.single_apply, Finset.sum_ite_eq']
    have hrest : (∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single i₀ 1)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [f, Function.update_of_ne hne, hne.symm]
    rw [hi₀_term, hrest, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right ha
  by_cases hi : i = i₀
  · exact hi ▸ hci₀
  · have h := LinearMap.congr_fun hc (Pi.single i (1 : K))
    rw [LinearMap.sum_apply, LinearMap.zero_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hci₀, zero_smul,
      LinearMap.zero_apply, zero_add] at h
    have hsum : (∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single i 1)) = c i := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [LinearMap.smul_apply, show f j = LinearMap.proj j from
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,
          LinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero],
        Finset.sum_ite_eq']
      simp [Finset.mem_erase, hi]
    rwa [hsum] at h

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top {K κ : Type*} [Field K] [Fintype κ]
    {W : Submodule K (κ → K)} (hW : W ≠ ⊤) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : κ, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : κ → K, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero K ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual K (κ → K) := ψ.comp W.mkQ
  have hdecomp (u : κ → K) : u = ∑ j : κ, u j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma approxProd_update_linearComb_eq {L : Type*} [Field L] [NumberField L]
    [DecidableEq (FinitePlace L)]
    {m : ℕ} (hm : 1 ≤ m) (v₀ : InfinitePlace L) (i_max : Fin m)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (a : Fin m → L) (y : Fin m → L)
    (hu : ∀ i : Fin m, ∃ s ∈ (S : Set (HeightOneSpectrum (𝓞 L))).unit L, (s : L) = y i) :
    let Sfin : Finset (FinitePlace L) := S.image FinitePlace.mk
    let Lform : AbsoluteValue L ℝ → Fin m → Dual L (Fin m → L) := fun v ↦
      by
        classical
        exact if v = v₀.1 then
          Function.update (fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i)
            i_max (∑ j : Fin m, a j • LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) j)
        else fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i
    approxProd Finset.univ Sfin id Lform y =
      (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) ^ v₀.mult / Height.mulHeight y ^ m := by
  intro Sfin Lform
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  have hy_ne : y ≠ 0 := by
    obtain ⟨s, -, hs0⟩ := hu i₀
    exact fun h0 ↦ s.ne_zero (hs0.trans (congrFun h0 i₀))
  have hy_imax_pos : 0 < v₀ (y i_max) := by
    obtain ⟨s, -, hs⟩ := hu i_max
    rw [← hs]
    exact InfinitePlace.pos_iff.mpr (Units.ne_zero s)
  have hHy : Height.mulHeight y =
      (∏ v : InfinitePlace L, (⨆ j : Fin m, v (y j)) ^ v.mult) *
        ∏ v ∈ Sfin, ⨆ j : Fin m, v (y j) := by
    rw [NumberField.mulHeight_eq hy_ne]; congr 1
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ by
      by_contra hvS
      have hvS' : v.maximalIdeal ∉ S := fun hm' ↦
        hvS (Finset.mem_image.mpr ⟨v.maximalIdeal, hm', v.mk_maximalIdeal⟩)
      have hall1 (j : Fin m) : v (y j) = 1 := by
        obtain ⟨s, hsS, hsj⟩ := hu j
        rw [← v.mk_maximalIdeal, ← hsj]
        exact (Set.mem_unit_iff_finitePlace _ s).mp hsS v.maximalIdeal hvS'
      exact hv (by simp [hall1])
  have hL_v₀ : Lform v₀.1 =
      Function.update (fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i) i_max
        (∑ j : Fin m, a j • LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) j) := by
    simp [Lform]
  have hL_inf_ne (v : InfinitePlace L) (hv : v ≠ v₀) :
      Lform v.1 = fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i := by
    have h1 : v.1 ≠ v₀.1 := fun h ↦ hv (Subtype.ext h)
    simp [Lform, h1]
  have hL_fin (v : FinitePlace L) :
      Lform v.1 = fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i := by
    simp [Lform, finitePlace_val_ne_infinitePlace v v₀]
  have hv₀_prod :
      (∏ i : Fin m, v₀.1 (Lform v₀.1 i y)) =
        (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) * ∏ i : Fin m, v₀ (y i) := by
    rw [hL_v₀, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_max)]
    have h_imax : v₀.1 (Function.update
        (fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i) i_max
        (∑ j : Fin m, a j • LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) j) i_max y) =
        v₀ (∑ j : Fin m, a j * y j) := by
      simp [InfinitePlace.coe_apply]
    have h_erase :
        (∏ i ∈ Finset.univ.erase i_max, v₀.1 (Function.update
          (fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i) i_max
          (∑ j : Fin m, a j • LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) j) i y)) =
          ∏ i ∈ Finset.univ.erase i_max, v₀ (y i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hi), InfinitePlace.coe_apply]
    rw [h_imax, h_erase, ← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦ v₀ (y i))
      (Finset.mem_univ i_max), ← mul_assoc, div_mul_cancel₀ _ hy_imax_pos.ne']
  have hnum_prod :
      (∏ v : InfinitePlace L, (∏ i : Fin m, v.1 (Lform v.1 i y)) ^ v.mult) *
        (∏ v ∈ Sfin, ∏ i : Fin m, v.1 (Lform v.1 i y)) =
        (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) ^ v₀.mult := by
    have hinf_split :
        (∏ v : InfinitePlace L, (∏ i : Fin m, v.1 (Lform v.1 i y)) ^ v.mult) =
          (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) ^ v₀.mult *
            ∏ v : InfinitePlace L, (∏ i : Fin m, v (y i)) ^ v.mult := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), hv₀_prod, mul_pow,
        mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun v : InfinitePlace L ↦
        (∏ i : Fin m, v (y i)) ^ v.mult) (Finset.mem_univ v₀)]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [hL_inf_ne v (Finset.ne_of_mem_erase hv)]
      simp [InfinitePlace.coe_apply]
    have hfin_eq :
        (∏ v ∈ Sfin, ∏ i : Fin m, v.1 (Lform v.1 i y)) =
          ∏ v ∈ Sfin, ∏ i : Fin m, v (y i) :=
      Finset.prod_congr rfl fun v _ ↦ by
        rw [hL_fin v]; simp [FinitePlace.coe_apply]
    have hunit_one :
        (∏ v : InfinitePlace L, (∏ i : Fin m, v (y i)) ^ v.mult) *
          (∏ v ∈ Sfin, ∏ i : Fin m, v (y i)) = 1 := by
      rw [(Finset.prod_congr rfl fun v _ ↦ (Finset.prod_pow _ _ _).symm).trans Finset.prod_comm,
        Finset.prod_comm (s := Sfin), ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      obtain ⟨s, hsS, hsi⟩ := hu i
      rw [← hsi, Finset.prod_image (fun _ _ _ _ h ↦ FinitePlace.mk_eq_iff.mp h)]
      exact NumberField.prod_abs_eq_one_of_mem_unit S hsS
    rw [hinf_split, hfin_eq, mul_assoc, hunit_one, mul_one]
  have hden_prod :
      (∏ v : InfinitePlace L, ((⨆ j : Fin m, v (y j)) ^ m) ^ v.mult) *
        (∏ v ∈ Sfin, (⨆ j : Fin m, v (y j)) ^ m) = Height.mulHeight y ^ m := by
    rw [hHy, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← pow_mul, mul_comm, pow_mul]
  rw [approxProd_def]
  simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply]
  have hinf_rewrite :
      (∏ v : InfinitePlace L,
        (∏ i : Fin m, v.1 (Lform v.1 i y) / ⨆ j : Fin m, v (y j)) ^ v.mult) =
      (∏ v : InfinitePlace L, (∏ i : Fin m, v.1 (Lform v.1 i y)) ^ v.mult) /
        (∏ v : InfinitePlace L, ((⨆ j : Fin m, v (y j)) ^ m) ^ v.mult) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  have hfin_rewrite :
      (∏ v ∈ Sfin, ∏ i : Fin m, v.1 (Lform v.1 i y) / ⨆ j : Fin m, v (y j)) =
      (∏ v ∈ Sfin, ∏ i : Fin m, v.1 (Lform v.1 i y)) /
        (∏ v ∈ Sfin, (⨆ j : Fin m, v (y j)) ^ m) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hinf_rewrite, hfin_rewrite, div_mul_div_comm, hnum_prod, hden_prod]

private theorem finite_setOf_norm_sum_galois_le_const_mul_aux
    {L : Type*} [Field L] [NumberField L] (φ : L →+* ℂ)
    {Γ : Subgroup Lˣ} (hΓ : Γ.FG) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ (τ : Fin m → (L ≃ₐ[ℚ] L)) (a : Fin m → L), (∀ i, a i ≠ 0) →
        ∀ {C ε : ℝ}, 0 < C → 0 < ε →
          {u : Γ |
            (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
            ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ ≤
              C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)}.Finite := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm τ a ha C ε hC hε
    classical
    by_cases hm1 : m = 1
    · subst hm1
      let B : ℝ := (C / ‖φ (a 0)‖) ^ ε⁻¹
      have hfinL :
          {x : L | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L ∧
            NumberField.absMulHeight₁ x ≤ B}.Finite :=
        TauCeti.finite_setOf_absMulHeight₁_le (Module.finrank ℚ L) B
      have hinj : Function.Injective (fun u : Γ ↦ ((u : Lˣ) : L)) :=
        fun u₁ u₂ h ↦ Subtype.ext (Units.ext h)
      refine (hfinL.preimage hinj.injOn).subset fun u ⟨_, hle⟩ ↦ ?_
      refine ⟨Algebra.IsAlgebraic.isAlgebraic ((u : Lˣ) : L),
        minpoly.natDegree_le ((u : Lˣ) : L), ?_⟩
      have ha0_pos : 0 < ‖φ (a 0)‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr (ha 0))
      have hu0_pos : 0 < ‖φ (τ 0 ((u : Lˣ) : L))‖ :=
        norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr
          ((map_ne_zero_iff _ (τ 0).injective).mpr (u : Lˣ).ne_zero))
      have hsum_eq :
          ‖∑ i : Fin 1, φ (a i * τ i ((u : Lˣ) : L))‖ =
            ‖φ (a 0)‖ * ‖φ (τ 0 ((u : Lˣ) : L))‖ := by
        rw [Fin.sum_univ_one, map_mul, norm_mul]
      have hsup_eq : (⨆ i : Fin 1, ‖φ (τ i ((u : Lˣ) : L))‖) = ‖φ (τ 0 ((u : Lˣ) : L))‖ :=
        ciSup_unique
      rw [hsum_eq, hsup_eq] at hle
      have hcancel : ‖φ (a 0)‖ ≤ C * NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) := by
        have h1 : ‖φ (a 0)‖ * ‖φ (τ 0 ((u : Lˣ) : L))‖ ≤
            (C * NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)) *
              ‖φ (τ 0 ((u : Lˣ) : L))‖ := by
          linarith
        exact le_of_mul_le_mul_right h1 hu0_pos
      have hH_ge : 1 ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) :=
        NumberField.one_le_absMulHeight₁ ((u : Lˣ) : L)
      have hH_pos : 0 < NumberField.absMulHeight₁ ((u : Lˣ) : L) := zero_lt_one.trans_le hH_ge
      rw [Real.rpow_neg hH_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hH_pos ε)]
        at hcancel
      have hrpow_le : NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ ε ≤ C / ‖φ (a 0)‖ := by
        rw [le_div_iff₀ ha0_pos, mul_comm]
        exact hcancel
      calc NumberField.absMulHeight₁ ((u : Lˣ) : L)
          = (NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ ε) ^ ε⁻¹ := by
            rw [← Real.rpow_mul hH_pos.le, mul_inv_cancel₀ hε.ne', Real.rpow_one]
        _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg hH_pos.le ε) hrpow_le (inv_nonneg.mpr hε.le)
    · have hm2 : 2 ≤ m := by omega
      have hcard_fin : 2 ≤ Fintype.card (Fin m) := by simpa using hm2
      obtain ⟨S, hS⟩ := exists_finset_galois_sUnit_of_fg hΓ
      let Sfin : Finset (FinitePlace L) := S.image FinitePlace.mk
      let v₀ : InfinitePlace L := InfinitePlace.mk φ
      let D : ℕ := Module.finrank ℚ L
      have hD_pos : 0 < D := Module.finrank_pos
      let η : ℝ := ε / (2 * (m : ℝ) * (D : ℝ))
      have hη_pos : 0 < η := by positivity
      let Lform : Fin m → AbsoluteValue L ℝ → Fin m → Dual L (Fin m → L) := fun i_max v ↦
        if v = v₀.1 then
          Function.update (fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i)
            i_max (∑ j : Fin m, a j • LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) j)
        else fun i : Fin m ↦ LinearMap.proj (R := L) (φ := fun _ : Fin m ↦ L) i
      choose T_max hT_prop hT_cov using fun i_max : Fin m ↦
        NumberField.schmidt_subspace_theorem hcard_fin Finset.univ Sfin id
          (fun _ _ ↦ ⟨rfl⟩) (fun _ _ ↦ ⟨rfl⟩) (Lform i_max)
          (fun v _ ↦ by
            by_cases hv : v = v₀
            · subst hv; simp only [Lform, ↓reduceIte]
              exact linearIndependent_update_sum_linearComb i_max (ha i_max)
            · have hv1 : v.1 ≠ v₀.1 := fun h ↦ hv (Subtype.ext h)
              simp only [Lform, hv1, ↓reduceIte]
              exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
                simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : L)))
          (fun v _ ↦ by
            simp only [Lform, finitePlace_val_ne_infinitePlace v v₀, ↓reduceIte]
            exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
              simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : L)))
          hη_pos
      let Tall : Finset (Submodule L (Fin m → L)) := Finset.univ.biUnion T_max
      have hTall_prop : ∀ W ∈ Tall, W ≠ ⊤ := fun W hW ↦ by
        rcases Finset.mem_biUnion.mp hW with ⟨i_max, -, hWi⟩
        exact hT_prop i_max W hWi
      let B₀ : ℝ := (max 1 (C ^ v₀.mult)) ^ (2 / ε)
      have hsmall_fin : {u : Γ | NumberField.absMulHeight₁ ((u : Lˣ) : L) ≤ B₀}.Finite := by
        have hfinL :
            {x : L | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
              NumberField.absMulHeight₁ x ≤ B₀}.Finite :=
          TauCeti.finite_setOf_absMulHeight₁_le D B₀
        have hinj : Function.Injective (fun u : Γ ↦ ((u : Lˣ) : L)) :=
          fun u₁ u₂ h ↦ Subtype.ext (Units.ext h)
        exact (hfinL.preimage hinj.injOn).subset
          fun u hu ↦ ⟨Algebra.IsAlgebraic.isAlgebraic ((u : Lˣ) : L),
            minpoly.natDegree_le ((u : Lˣ) : L), hu⟩
      have hsub_fin : ∀ W ∈ Tall,
          {u : Γ |
            (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
            ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ ≤
              C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) ∧
            (fun i : Fin m ↦ τ i ((u : Lˣ) : L)) ∈ W}.Finite := by
        intro W hWT
        obtain ⟨b, hb_ne, hbW⟩ := exists_ne_zero_sum_mul_eq_zero_of_ne_top (hTall_prop W hWT)
        let I : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ b i ≠ 0
        have hI_ne : I.Nonempty :=
          let ⟨i, hi⟩ := Function.ne_iff.mp hb_ne
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let Subsets : Finset (Finset (Fin m)) := I.powerset.filter fun B₁ ↦ 2 ≤ B₁.card
        have hpiece : ∀ B₁ ∈ Subsets,
            {u : Γ |
              (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
              ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ ≤
                C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                  NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) ∧
              TauCeti.IsNondegenerateHomogeneousSolution
                (fun i : B₁ ↦ b i.1) (fun i : B₁ ↦ τ i.1 ((u : Lˣ) : L))}.Finite := by
          intro B₁ hB₁
          have hB₁_card : 2 ≤ B₁.card := (Finset.mem_filter.mp hB₁).2
          obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < B₁.card)
          let i₁B : B₁ := ⟨i₁, hi₁⟩
          let Pset : Set (Projectivization L (B₁ → L)) :=
            {p | ∃ (x : B₁ → L) (hx : x ≠ 0), p = Projectivization.mk L x hx ∧
              (∀ i : B₁, ∃ s ∈ (S : Set (HeightOneSpectrum (𝓞 L))).unit L, (s : L) = x i) ∧
              TauCeti.IsNondegenerateHomogeneousSolution (fun i : B₁ ↦ b i.1) x}
          have hPset_fin : Pset.Finite :=
            NumberField.finite_projectivization_nondegenerateHomogeneousSolution_sUnits S
              (fun i : B₁ ↦ b i.1)
          let ratioOf : Projectivization L (B₁ → L) → (B₁ → L) :=
            fun p i ↦ p.rep i / p.rep i₁B
          have hfiber : ∀ p ∈ Pset,
              {u : Γ |
                (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
                ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ ≤
                  C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                    NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) ∧
                ∀ i : B₁, τ i.1 ((u : Lˣ) : L) = ratioOf p i * τ i₁ ((u : Lˣ) : L)}.Finite := by
            intro p _
            let lam : B₁ → L := ratioOf p
            by_cases hlam_nz : ∀ i : B₁, lam i ≠ 0
            swap
            · refine Set.finite_empty.subset fun u ⟨_, _, hrel⟩ ↦ hlam_nz fun i ↦ ?_
              have hτ_ne : τ i.1 ((u : Lˣ) : L) ≠ 0 :=
                (map_ne_zero_iff _ (τ i.1).injective).mpr (u : Lˣ).ne_zero
              intro h0
              apply hτ_ne
              have h0' : ratioOf p i = 0 := h0
              rw [hrel i, h0', zero_mul]
            let Ired : Finset (Fin m) := insert i₁ (Finset.univ \ B₁)
            have hi₁_notMem : i₁ ∉ Finset.univ \ B₁ := by simp [hi₁]
            have hB₁_le : B₁.card ≤ m := by
              simpa [Fintype.card_fin] using Finset.card_le_univ B₁
            have hIred_card : Ired.card + B₁.card = m + 1 := by
              rw [Finset.card_insert_of_notMem hi₁_notMem, Finset.card_sdiff,
                Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              omega
            let m' : ℕ := Ired.card
            have hm'_pos : 1 ≤ m' := by omega
            have hm'_lt : m' < m := by omega
            let e : Fin m' ≃ Ired := Ired.equivFin.symm
            let τ' : Fin m' → (L ≃ₐ[ℚ] L) := fun k ↦ τ (e k).1
            let a' : Fin m' → L := fun k ↦
              if (e k).1 = i₁ then ∑ i : B₁, a i.1 * lam i else a (e k).1
            by_cases ha' : ∀ k : Fin m', a' k ≠ 0
            swap
            · obtain ⟨k₀, hk₀⟩ := not_forall.mp ha'
              push Not at hk₀
              refine Set.finite_empty.subset fun u ⟨hnondeg, _, hrel⟩ ↦ ?_
              by_cases hek : (e k₀).1 = i₁
              · have hsum_B₁ : ∑ i : B₁, a i.1 * τ i.1 ((u : Lˣ) : L) = 0 := by
                  have h1 : (∑ i : B₁, a i.1 * lam i) * τ i₁ ((u : Lˣ) : L) = 0 := by
                    have ha'0 : ∑ i : B₁, a i.1 * lam i = 0 := by simpa [a', hek] using hk₀
                    rw [ha'0, zero_mul]
                  rw [← h1, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [mul_assoc, ← hrel i]
                have hsum_B₁' : ∑ i ∈ B₁, a i * τ i ((u : Lˣ) : L) = 0 := by
                  rwa [← Finset.sum_coe_sort B₁ (fun i ↦ a i * τ i ((u : Lˣ) : L))]
                exact hnondeg B₁ ⟨i₁, hi₁⟩ hsum_B₁'
              · exact ha (e k₀).1 (by simpa [a', hek] using hk₀)
            let C_lam : ℝ := max 1 (⨆ i : B₁, ‖φ (lam i)‖)
            have hC_lam_ge : 1 ≤ C_lam := le_max_left _ _
            have hC_lam_pos : 0 < C_lam := zero_lt_one.trans_le hC_lam_ge
            have hih := ih m' hm'_lt hm'_pos τ' a' ha' (C := C * C_lam) (ε := ε)
              (mul_pos hC hC_lam_pos) hε
            refine hih.subset fun u ⟨hnondeg, hnorm, hrel⟩ ↦ ⟨?_, ?_⟩
            · have hsum_rel {S : Finset (Fin m)} (hS_sub : S ⊆ Ired) :
                  (∑ j ∈ S,
                    (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L)) =
                    ∑ j ∈ (if i₁ ∈ S then B₁ ∪ S.erase i₁ else S), a j * τ j ((u : Lˣ) : L) := by
                by_cases hi₁_S : i₁ ∈ S
                · simp only [hi₁_S, ↓reduceIte]
                  have hdisj : Disjoint B₁ (S.erase i₁) :=
                    Finset.disjoint_left.mpr fun j hjB hjE ↦ by
                      rcases Finset.mem_insert.mp (hS_sub (Finset.mem_of_mem_erase hjE)) with
                        rfl | hjDiff
                      · exact Finset.ne_of_mem_erase hjE rfl
                      · exact (Finset.mem_sdiff.mp hjDiff).2 hjB
                  rw [← Finset.add_sum_erase S _ hi₁_S, Finset.sum_union hdisj]
                  congr 1
                  · simp only [↓reduceIte, Finset.sum_mul]
                    rw [← Finset.sum_coe_sort B₁ (fun i ↦ a i * τ i ((u : Lˣ) : L))]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [mul_assoc, ← hrel i]
                  · refine Finset.sum_congr rfl fun j hj ↦ ?_
                    simp [Finset.ne_of_mem_erase hj]
                · simp only [hi₁_S, ↓reduceIte]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hne : j ≠ i₁ := fun heq ↦ hi₁_S (heq ▸ hj)
                  simp [hne]
              intro J' hJ'
              let Jred : Finset (Fin m) := J'.image (fun k ↦ (e k).1)
              have hJred_sub : Jred ⊆ Ired := fun j hj ↦ by
                rcases Finset.mem_image.mp hj with ⟨k, -, rfl⟩
                exact (e k).2
              have hsum_J' : ∑ k ∈ J', a' k * τ' k ((u : Lˣ) : L) =
                  ∑ j ∈ Jred,
                    (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L) := by
                refine (Finset.sum_image
                  (f := fun j : Fin m ↦
                    (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L))
                  (g := fun k : Fin m' ↦ (e k).1)
                  fun k₁ _ k₂ _ heq ↦ e.injective (Subtype.ext heq)).symm
              rw [hsum_J', hsum_rel hJred_sub]
              refine hnondeg _ ?_
              split_ifs
              · exact Finset.Nonempty.inl ⟨i₁, hi₁⟩
              · exact hJ'.image _
            · have hsum_tot :
                  ∑ k : Fin m', φ (a' k * τ' k ((u : Lˣ) : L)) =
                    ∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L)) := by
                rw [← map_sum, ← map_sum]
                congr 1
                have hIred_sum :
                    ∑ k : Fin m', a' k * τ' k ((u : Lˣ) : L) =
                      ∑ j ∈ Ired,
                        (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L) := by
                  have h1 : (∑ j ∈ Ired,
                      (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L)) =
                      ∑ j : Ired,
                        (if j.1 = i₁ then ∑ i : B₁, a i.1 * lam i else a j.1) *
                          τ j.1 ((u : Lˣ) : L) :=
                    (Finset.sum_coe_sort Ired _).symm
                  rw [h1]
                  dsimp only [a', τ']
                  exact Equiv.sum_comp e (fun j : Ired ↦
                    (if j.1 = i₁ then ∑ i : B₁, a i.1 * lam i else a j.1) *
                      τ j.1 ((u : Lˣ) : L))
                rw [hIred_sum, Finset.sum_insert hi₁_notMem]
                simp only [↓reduceIte, Finset.sum_mul]
                have hB₁_sum :
                    (∑ i : B₁, a i.1 * lam i * τ i₁ ((u : Lˣ) : L)) =
                      ∑ i ∈ B₁, a i * τ i ((u : Lˣ) : L) := by
                  rw [← Finset.sum_coe_sort B₁ (fun i ↦ a i * τ i ((u : Lˣ) : L))]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [mul_assoc, ← hrel i]
                have hdiff_sum :
                    (∑ j ∈ Finset.univ \ B₁,
                      (if j = i₁ then ∑ i : B₁, a i.1 * lam i else a j) * τ j ((u : Lˣ) : L)) =
                      ∑ j ∈ Finset.univ \ B₁, a j * τ j ((u : Lˣ) : L) :=
                  Finset.sum_congr rfl fun j hj ↦ by
                    have hne : j ≠ i₁ := fun heq ↦ hi₁_notMem (heq ▸ hj)
                    simp [hne]
                rw [hB₁_sum, hdiff_sum, add_comm, Finset.sum_sdiff (Finset.subset_univ B₁)]
              have hsup_le :
                  (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) ≤
                    C_lam * (⨆ k : Fin m', ‖φ (τ' k ((u : Lˣ) : L))‖) := by
                have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
                have : Nonempty (Fin m') := ⟨⟨0, by omega⟩⟩
                have : Nonempty B₁ := ⟨i₁B⟩
                refine ciSup_le fun i ↦ ?_
                by_cases hiB : i ∈ B₁
                · obtain ⟨k₀, hk₀⟩ := e.surjective ⟨i₁, Finset.mem_insert_self i₁ _⟩
                  have hk₀_val : (e k₀).1 = i₁ := congrArg Subtype.val hk₀
                  have hterm :
                      ‖φ (τ i ((u : Lˣ) : L))‖ =
                        ‖φ (lam ⟨i, hiB⟩)‖ * ‖φ (τ' k₀ ((u : Lˣ) : L))‖ := by
                    rw [hrel ⟨i, hiB⟩, map_mul, norm_mul]
                    simp [τ', hk₀_val, lam]
                  rw [hterm]
                  exact mul_le_mul
                    ((le_ciSup (f := fun j : B₁ ↦ ‖φ (lam j)‖) (Finite.bddAbove_range _)
                      ⟨i, hiB⟩).trans (le_max_right _ _))
                    (le_ciSup (f := fun k : Fin m' ↦ ‖φ (τ' k ((u : Lˣ) : L))‖)
                      (Finite.bddAbove_range _) k₀)
                    (norm_nonneg _) hC_lam_pos.le
                · have hi_Ired : i ∈ Ired :=
                    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩)
                  obtain ⟨k₀, hk₀⟩ := e.surjective ⟨i, hi_Ired⟩
                  have hk₀_val : (e k₀).1 = i := congrArg Subtype.val hk₀
                  have hterm : ‖φ (τ i ((u : Lˣ) : L))‖ = ‖φ (τ' k₀ ((u : Lˣ) : L))‖ := by
                    simp [τ', hk₀_val]
                  rw [hterm]
                  exact (le_ciSup (f := fun k : Fin m' ↦ ‖φ (τ' k ((u : Lˣ) : L))‖)
                    (Finite.bddAbove_range _) k₀).trans
                    (le_mul_of_one_le_left
                      (Real.iSup_nonneg fun k ↦ norm_nonneg _) hC_lam_ge)
              rw [hsum_tot]
              refine hnorm.trans ?_
              have hH_nn : 0 ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) :=
                Real.rpow_nonneg (zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)) _
              calc C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                    NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)
                  ≤ C * (C_lam * (⨆ k : Fin m', ‖φ (τ' k ((u : Lˣ) : L))‖)) *
                      NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) := by
                    gcongr
                _ = C * C_lam * (⨆ k : Fin m', ‖φ (τ' k ((u : Lˣ) : L))‖) *
                      NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) := by ring
          refine (hPset_fin.biUnion hfiber).subset fun u ⟨hnondeg, hnorm, hsolB₁⟩ ↦ ?_
          let x : B₁ → L := fun i ↦ τ i.1 ((u : Lˣ) : L)
          have hx_ne : x ≠ 0 := fun h0 ↦
            (map_ne_zero_iff _ (τ i₁).injective).mpr (u : Lˣ).ne_zero (congrFun h0 i₁B)
          have hp_mem : Projectivization.mk L x hx_ne ∈ Pset :=
            ⟨x, hx_ne, rfl, fun i ↦ ⟨Units.map (τ i.1).toMonoidHom u.1,
              hS u.1 u.2 (τ i.1), rfl⟩, hsolB₁⟩
          refine Set.mem_biUnion hp_mem ⟨hnondeg, hnorm, fun i ↦ ?_⟩
          obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L x hx_ne
          have hrep (j : B₁) : (Projectivization.mk L x hx_ne).rep j = (c : L) * x j := by
            simpa [Units.smul_def] using (congrFun hc j).symm
          have hxi₁_ne : x i₁B ≠ 0 :=
            (map_ne_zero_iff _ (τ i₁).injective).mpr (u : Lˣ).ne_zero
          simp only [ratioOf, hrep i, hrep i₁B]
          rw [mul_div_mul_left _ _ c.ne_zero, div_mul_cancel₀ _ hxi₁_ne]
        refine (Subsets.finite_toSet.biUnion hpiece).subset fun u ⟨hnondeg, hnorm, huW⟩ ↦ ?_
        have hsum_I : ∑ i ∈ I, b i * τ i ((u : Lˣ) : L) = 0 := by
          rw [← hbW (fun i : Fin m ↦ τ i ((u : Lˣ) : L)) huW]
          refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
          have hbi0 : b i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hbi0]
        obtain ⟨B₁, hB₁C, hB₁min⟩ := Finset.exists_min_image
          (I.powerset.filter fun J ↦ J.Nonempty ∧ ∑ i ∈ J, b i * τ i ((u : Lˣ) : L) = 0) Finset.card
          ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hI_ne, hsum_I⟩⟩
        rcases Finset.mem_filter.mp hB₁C with ⟨hB₁I, hB₁_ne, hB₁_sum⟩
        rw [Finset.mem_powerset] at hB₁I
        have hB₁_card : 2 ≤ B₁.card := by
          by_contra hlt
          obtain ⟨i₀, rfl⟩ :=
            Finset.card_eq_one.mp (by have := hB₁_ne.card_pos; omega : B₁.card = 1)
          rw [Finset.sum_singleton] at hB₁_sum
          exact mul_ne_zero (Finset.mem_filter.mp (hB₁I (Finset.mem_singleton_self i₀))).2
            ((map_ne_zero_iff _ (τ i₀).injective).mpr (u : Lˣ).ne_zero) hB₁_sum
        have hB₁_nondeg : TauCeti.IsNondegenerateHomogeneousSolution
            (fun i : B₁ ↦ b i.1) (fun i : B₁ ↦ τ i.1 ((u : Lˣ) : L)) :=
          TauCeti.isNondegenerateHomogeneousSolution_iff.mpr
            ⟨by rwa [Finset.sum_coe_sort B₁ (fun i ↦ b i * τ i ((u : Lˣ) : L))],
             fun K hKne hKuniv hK0 ↦ by
              let K' : Finset (Fin m) := K.map (Function.Embedding.subtype _)
              have hK'_sub : K' ⊆ B₁ := fun i hi ↦ by
                rcases Finset.mem_map.mp hi with ⟨⟨i', hi'⟩, -, rfl⟩; exact hi'
              have hK'_ssub : K' ⊂ B₁ := Finset.ssubset_iff_subset_ne.mpr
                ⟨hK'_sub, fun heq ↦ hKuniv <| by
                  ext ⟨i, hi⟩; simp only [Finset.mem_univ, iff_true]
                  rcases Finset.mem_map.mp (heq ▸ hi : i ∈ K') with ⟨⟨i', hi'⟩, hmem, hii⟩
                  change i' = i at hii; subst hii; exact hmem⟩
              exact not_lt_of_ge (hB₁min K' (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (hK'_sub.trans hB₁I), hKne.map,
                  by simpa [K', Finset.sum_map] using hK0⟩)) (Finset.card_lt_card hK'_ssub)⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₁I, hB₁_card⟩)
          ⟨hnondeg, hnorm, hB₁_nondeg⟩
      refine (hsmall_fin.union (Tall.finite_toSet.biUnion hsub_fin)).subset
        fun u ⟨hnondeg, hnorm⟩ ↦ ?_
      by_cases hH : NumberField.absMulHeight₁ ((u : Lˣ) : L) ≤ B₀
      · exact Or.inl hH
      right; push Not at hH
      let i₀ : Fin m := ⟨0, by omega⟩
      have : Nonempty (Fin m) := ⟨i₀⟩
      let y : Fin m → L := fun i ↦ τ i ((u : Lˣ) : L)
      have hy_ne : y ≠ 0 := fun h0 ↦
        ((map_ne_zero_iff _ (τ i₀).injective).mpr (u : Lˣ).ne_zero) (congrFun h0 i₀)
      obtain ⟨i_max, hi_max⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin m ↦ v₀ (y i))
      have hv₀_y (i : Fin m) : v₀ (y i) = ‖φ (τ i ((u : Lˣ) : L))‖ := rfl
      have hsup_v₀ : (⨆ i : Fin m, v₀ (y i)) = ⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖ := rfl
      have hy_imax_pos : 0 < v₀ (y i_max) := by
        rw [hv₀_y]
        exact norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr
          ((map_ne_zero_iff _ (τ i_max).injective).mpr (u : Lˣ).ne_zero))
      have hsum_v₀ :
          v₀ (∑ j : Fin m, a j * y j) = ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ := by
        rw [InfinitePlace.apply, map_sum]
      have hdiv_le : v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max) ≤
          C * NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) := by
        rw [div_le_iff₀ hy_imax_pos, hsum_v₀, hi_max, hsup_v₀]
        calc ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖
            ≤ C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
                NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) :=
              hnorm
          _ = C * NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) *
                (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) := by
              ring
      have hH_ge : 1 ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) :=
        NumberField.one_le_absMulHeight₁ ((u : Lˣ) : L)
      have hH_pos : 0 < NumberField.absMulHeight₁ ((u : Lˣ) : L) := zero_lt_one.trans_le hH_ge
      have hC_pow_le : C ^ v₀.mult ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (ε / 2) := by
        have hB₀_nn : 0 ≤ B₀ := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
        have h1 : C ^ v₀.mult ≤ max 1 (C ^ v₀.mult) := le_max_right _ _
        have h2 : max 1 (C ^ v₀.mult) = B₀ ^ (ε / 2) := by
          dsimp only [B₀]
          rw [← Real.rpow_mul (zero_le_one.trans (le_max_left _ _)),
            show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one]
        exact h1.trans (h2 ▸ Real.rpow_le_rpow hB₀_nn hH.le (half_pos hε).le)
      have hmult_ge1 : (1 : ℝ) ≤ (v₀.mult : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr v₀.mult_ne_zero
      have hpow_mult :
          (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) ^ v₀.mult ≤
            NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-(ε / 2)) := by
        have hnn : 0 ≤ v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max) :=
          div_nonneg (apply_nonneg _ _) hy_imax_pos.le
        calc (v₀ (∑ j : Fin m, a j * y j) / v₀ (y i_max)) ^ v₀.mult
            ≤ (C * NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)) ^ v₀.mult :=
              pow_le_pow_left₀ hnn hdiv_le v₀.mult
          _ = C ^ v₀.mult * (NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)) ^ v₀.mult :=
              mul_pow _ _ _
          _ ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (ε / 2) *
                NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-(v₀.mult : ℝ) * ε) := by
              refine mul_le_mul hC_pow_le ?_ (pow_nonneg (Real.rpow_nonneg hH_pos.le _) _)
                (Real.rpow_nonneg hH_pos.le _)
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le,
                show -ε * (v₀.mult : ℝ) = -(v₀.mult : ℝ) * ε by ring]
          _ ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (ε / 2) *
                NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hH_ge (by nlinarith))
                (Real.rpow_nonneg hH_pos.le _)
          _ = NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-(ε / 2)) := by
              rw [← Real.rpow_add hH_pos]
              ring_nf
      have hHy_le : Height.mulHeight y ≤ NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (m * D) := by
        calc Height.mulHeight y
            ≤ Height.mulHeightAff y := Height.mulHeight_le_mulHeightAff y
          _ ≤ ∏ i : Fin m, Height.mulHeight₁ (y i) := Height.mulHeightAff_le_prod_mulHeight₁ y
          _ = ∏ _i : Fin m, Height.mulHeight₁ ((u : Lˣ) : L) :=
              Finset.prod_congr rfl fun i _ ↦ NumberField.mulHeight₁_ringEquiv (τ i).toRingEquiv _
          _ = Height.mulHeight₁ ((u : Lˣ) : L) ^ m := by simp
          _ = (NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (D : ℝ)) ^ m := by
              rw [NumberField.absMulHeight₁_eq_rpow ((u : Lˣ) : L),
                ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne'), Real.rpow_one]
          _ = NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (m * D) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, mul_comm,
                ← Nat.cast_mul, Real.rpow_natCast]
      have hHy_pos : 0 < Height.mulHeight y := Height.mulHeight_pos y
      have hHy_eta :
          NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-(ε / 2)) ≤ Height.mulHeight y ^ (-η) := by
        calc NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-(ε / 2))
            = (NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (m * D)) ^ (-η) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
              congr 1
              dsimp only [η]
              have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
              push_cast
              field_simp [hm0, hD0]
          _ ≤ Height.mulHeight y ^ (-η) :=
              Real.rpow_le_rpow_of_nonpos hHy_pos hHy_le (neg_nonpos.mpr hη_pos.le)
      have happrox : approxProd Finset.univ Sfin id (Lform i_max) y ≤
          Height.mulHeight y ^ (-(Fintype.card (Fin m) : ℝ) - η) := by
        rw [approxProd_update_linearComb_eq hm v₀ i_max S a y
          (fun i ↦ ⟨Units.map (τ i).toMonoidHom u.1, hS u.1 u.2 (τ i), rfl⟩), Fintype.card_fin]
        rw [div_le_iff₀ (pow_pos hHy_pos m)]
        refine (hpow_mult.trans hHy_eta).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_add hHy_pos]
        ring_nf
      obtain ⟨W, hWT, hyW⟩ := hT_cov i_max y hy_ne happrox
      simp only [Set.mem_iUnion, Finset.mem_coe]
      exact ⟨W, Finset.mem_biUnion.mpr ⟨i_max, Finset.mem_univ i_max, hWT⟩, hnondeg, hnorm, hyW⟩

end GaloisLinearFormHelpers

namespace PaperLib.NumberField

/-- **Single-place conjugate $S$-unit linear form bound** (with explicit constant factor `C > 0`):
for a number field `L`, a complex embedding `φ : L →+* ℂ`, a finitely generated subgroup
`Γ ≤ Lˣ`, automorphisms `τ : Fin m → (L ≃ₐ[ℚ] L)` (`1 ≤ m`), nonzero coefficients `a : Fin m → L`,
and constants `C, ε > 0`, only finitely many `u ∈ Γ` have no vanishing nonempty subsum
`∑ i ∈ J, a i * τ i u` and satisfy
`‖∑ i, φ (a i * τ i u)‖ ≤ C * (⨆ i, ‖φ (τ i u)‖) * NumberField.absMulHeight₁ (u : L) ^ (-ε)`. -/
theorem finite_setOf_norm_sum_galois_le_const_mul {L : Type*} [Field L] [_root_.NumberField L]
    (φ : L →+* ℂ) {m : ℕ} (hm : 1 ≤ m) {Γ : Subgroup Lˣ} (hΓ : Γ.FG)
    (τ : Fin m → (L ≃ₐ[ℚ] L)) (a : Fin m → L) (ha : ∀ i, a i ≠ 0)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    {u : Γ |
      (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
      ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ ≤
        C * (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
          _root_.NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)}.Finite :=
  finite_setOf_norm_sum_galois_le_const_mul_aux φ hΓ m hm τ a ha hC hε

/-- **Single-place conjugate $S$-unit linear form bound** (Corvaja–Zannier): for a number field
`L`, a complex embedding `φ : L →+* ℂ`, a finitely generated subgroup `Γ ≤ Lˣ`, automorphisms
`τ : Fin m → (L ≃ₐ[ℚ] L)` (`1 ≤ m`), nonzero coefficients `a : Fin m → L`, and `ε > 0`, only
finitely many `u ∈ Γ` have no vanishing nonempty subsum `∑ i ∈ J, a i * τ i u` and satisfy
`‖∑ i, φ (a i * τ i u)‖ < (⨆ i, ‖φ (τ i u)‖) * NumberField.absMulHeight₁ (u : L) ^ (-ε)`. -/
theorem finite_setOf_norm_sum_galois_lt {L : Type*} [Field L] [_root_.NumberField L]
    (φ : L →+* ℂ) {m : ℕ} (hm : 1 ≤ m) {Γ : Subgroup Lˣ} (hΓ : Γ.FG)
    (τ : Fin m → (L ≃ₐ[ℚ] L)) (a : Fin m → L) (ha : ∀ i, a i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    {u : Γ |
      (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
      ‖∑ i : Fin m, φ (a i * τ i ((u : Lˣ) : L))‖ <
        (⨆ i : Fin m, ‖φ (τ i ((u : Lˣ) : L))‖) *
          _root_.NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)}.Finite :=
  (finite_setOf_norm_sum_galois_le_const_mul φ hm hΓ τ a ha zero_lt_one hε).subset
    fun _ ⟨hnd, hlt⟩ ↦ ⟨hnd, by simpa only [one_mul] using hlt.le⟩

end PaperLib.NumberField

namespace PaperLib.IntermediateField

/-- **Single-place conjugate $S$-unit linear form bound** for a finite-dimensional intermediate
field `L : IntermediateField ℚ ℂ`: for a finitely generated subgroup `Γ ≤ Lˣ`, automorphisms
`τ : Fin m → (L ≃ₐ[ℚ] L)` (`1 ≤ m`), nonzero coefficients `a : Fin m → L`, and `ε > 0`, only
finitely many `u ∈ Γ` have no vanishing nonempty subsum `∑ i ∈ J, a i * τ i u` and satisfy
`‖∑ i, (a i * τ i u : ℂ)‖ < (⨆ i, ‖(τ i u : ℂ)‖) * NumberField.absMulHeight₁ (u : L) ^ (-ε)`. -/
theorem finite_setOf_norm_sum_galois_lt {L : _root_.IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ L]
    {m : ℕ} (hm : 1 ≤ m) {Γ : Subgroup Lˣ} (hΓ : Γ.FG)
    (τ : Fin m → (L ≃ₐ[ℚ] L)) (a : Fin m → L) (ha : ∀ i, a i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    {u : Γ |
      (∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a i * τ i ((u : Lˣ) : L) ≠ 0) ∧
      ‖∑ i : Fin m, ((a i * τ i ((u : Lˣ) : L) : L) : ℂ)‖ <
        (⨆ i : Fin m, ‖((τ i ((u : Lˣ) : L) : L) : ℂ)‖) *
          _root_.NumberField.absMulHeight₁ ((u : Lˣ) : L) ^ (-ε)}.Finite :=
  have : _root_.NumberField L := {}
  PaperLib.NumberField.finite_setOf_norm_sum_galois_lt L.val hm hΓ τ a ha hε

end PaperLib.IntermediateField

namespace PaperLib.NumberField

/-- Every finite place valuation `v z` in a number field `L` is bounded by
`NumberField.absMulHeight₁ z ^ Module.finrank ℚ L`. -/
theorem finitePlace_apply_le_absMulHeight₁_pow {L : Type*} [Field L] [_root_.NumberField L]
    (v : FinitePlace L) (z : L) :
    v z ≤ _root_.NumberField.absMulHeight₁ z ^ Module.finrank ℚ L := by
  classical
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, _root_.NumberField.absMulHeight₁_zero, one_pow, zero_le_one]
  have h1 : v z ≤ max 1 (v z) := le_max_right 1 (v z)
  have h2 : max 1 (v z) ≤ Height.mulHeight₁ z := by
    rw [_root_.NumberField.mulHeight₁_eq z]
    have hinf : (1 : ℝ) ≤ ∏ w : InfinitePlace L, max (w z) 1 ^ w.mult :=
      Finset.prod_induction _ (fun x ↦ 1 ≤ x)
        (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun w _ ↦ one_le_pow₀ (le_max_right _ 1))
    have hfin_le : max 1 (v z) ≤ ∏ᶠ u : FinitePlace L, max (u z) 1 := by
      rw [max_comm]
      have hfin_supp : Function.HasFiniteMulSupport (fun u : FinitePlace L ↦ max (u z) 1) :=
        (FinitePlace.hasFiniteMulSupport hz).max Function.hasFiniteMulSupport_one
      by_cases hv : v ∈ Function.mulSupport (fun u : FinitePlace L ↦ max (u z) 1)
      · have hv_fin : v ∈ hfin_supp.toFinset := hfin_supp.mem_toFinset.mpr hv
        rw [finprod_eq_prod _ hfin_supp, ← Finset.mul_prod_erase _ _ hv_fin]
        exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ 1))
          (Finset.prod_induction _ (fun x ↦ 1 ≤ x)
            (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun _ _ ↦ le_max_right _ 1))
      · have hv1 : max (v z) 1 = 1 := by
          by_contra hne
          exact hv (Function.mem_mulSupport.mpr hne)
        rw [hv1, finprod_eq_prod _ hfin_supp]
        exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
          (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          (fun _ _ ↦ le_max_right _ 1)
    calc max 1 (v z)
        = 1 * max 1 (v z) := (one_mul _).symm
      _ ≤ (∏ w : InfinitePlace L, max (w z) 1 ^ w.mult) * max 1 (v z) :=
          mul_le_mul_of_nonneg_right hinf (le_trans zero_le_one (le_max_left 1 _))
      _ ≤ (∏ w : InfinitePlace L, max (w z) 1 ^ w.mult) * ∏ᶠ u : FinitePlace L, max (u z) 1 :=
          mul_le_mul_of_nonneg_left hfin_le
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ 1)) _)
  have h3 : Height.mulHeight₁ z = _root_.NumberField.absMulHeight₁ z ^ Module.finrank ℚ L := by
    rw [_root_.NumberField.absMulHeight₁_eq_rpow z, ← Real.rpow_natCast,
      ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]
  exact (h1.trans h2).trans_eq h3

end PaperLib.NumberField

namespace PaperLib.Real

/-- For a fixed real algebraic number `ξ` and `ε > 0`, only finitely many nonzero integers `q`
satisfy `0 < Real.distInt (q * ξ) < |q| ^ (-1 - ε)`. -/
theorem finite_int_distInt_mul_lt {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ) {ε : ℝ} (hε : 0 < ε) :
    {q : ℤ | q ≠ 0 ∧ 0 < _root_.Real.distInt ((q : ℝ) * ξ) ∧
      _root_.Real.distInt ((q : ℝ) * ξ) < |(q : ℝ)| ^ (-1 - ε)}.Finite := by
  classical
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = ξ
  · rcases hrat with ⟨r, rfl⟩
    let B : ℕ := r.den
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)
    refine (Set.finite_Ioo (-(B : ℤ)) (B : ℤ)).subset fun q ⟨hq0, hpos, hlt⟩ ↦ ?_
    let p : ℤ := round ((q : ℝ) * (r : ℝ))
    let N : ℤ := q * r.num - p * (r.den : ℤ)
    have hdiff : _root_.Real.distInt ((q : ℝ) * (r : ℝ)) = |(N : ℝ)| / (r.den : ℝ) := by
      rw [_root_.Real.distInt_def]
      have hcast : (q : ℝ) * (r : ℝ) - (p : ℝ) = (N : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def]
        dsimp only [N]
        push_cast
        field_simp [hB_pos.ne']
      rw [hcast, abs_div, Nat.abs_cast]
    have hN0 : N ≠ 0 := fun h0 ↦ by
      rw [hdiff, h0, Int.cast_zero, abs_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hN_ge : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    have hq_pos : 0 < |(q : ℝ)| := zero_lt_one.trans_le hq_ge
    have hinv_lt : (B : ℝ)⁻¹ < |(q : ℝ)|⁻¹ := by
      calc (B : ℝ)⁻¹ = 1 / (r.den : ℝ) := (one_div _).symm
        _ ≤ |(N : ℝ)| / (r.den : ℝ) := div_le_div_of_nonneg_right hN_ge hB_pos.le
        _ < |(q : ℝ)| ^ (-1 - ε) := hdiff ▸ hlt
        _ ≤ |(q : ℝ)| ^ (-1 : ℝ) := _root_.Real.rpow_le_rpow_of_exponent_le hq_ge (by linarith)
        _ = |(q : ℝ)|⁻¹ := _root_.Real.rpow_neg_one _
    have habs_lt : |(q : ℝ)| < (B : ℝ) := (inv_lt_inv₀ hB_pos hq_pos).mp hinv_lt
    have habs_int : |q| < (B : ℤ) := by exact_mod_cast habs_lt
    exact abs_lt.mp habs_int
  · let C : ℝ := (|ξ| + 1) ^ ((2 + ε) / (ε / 2))
    let R : Set ℚ := {r : ℚ | Height.mulHeight₁ r ≤ C} ∪
      {r : ℚ | |(r : ℝ) - ξ| ≤ Height.mulHeight₁ r ^ (-(2 + ε / 2))}
    have hR_fin : R.Finite :=
      (Northcott.finite_le (h := Height.mulHeight₁ (K := ℚ)) C).union
        (IsAlgebraic.finite_setOfPred_abs_sub_le_mulHeight₁_rpow_neg hξ (by linarith))
    let Q : ℚ → Set ℤ := fun r ↦
      {q : ℤ | q ≠ 0 ∧ _root_.Real.distInt ((q : ℝ) * ξ) < |(q : ℝ)| ^ (-1 - ε) ∧
        (round ((q : ℝ) * ξ) : ℚ) / (q : ℚ) = r}
    have hQ_fin (r : ℚ) : (Q r).Finite := by
      have hne : ξ - (r : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hrat ⟨r, h.symm⟩
      have hdist_pos : 0 < |ξ - (r : ℝ)| := abs_pos.mpr hne
      let B : ℕ := Nat.ceil (|ξ - (r : ℝ)|⁻¹) + 1
      refine (Set.finite_Ioo (-(B : ℤ)) (B : ℤ)).subset ?_
      rintro q ⟨hq0, hlt, hr_eq⟩
      have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
      have hround_eq : (round ((q : ℝ) * ξ) : ℝ) = (q : ℝ) * (r : ℝ) := by
        have h1 : (round ((q : ℝ) * ξ) : ℚ) = (q : ℚ) * r :=
          ((div_eq_iff (Int.cast_ne_zero.mpr hq0)).mp hr_eq).trans (mul_comm r (q : ℚ))
        exact_mod_cast h1
      have hmul_lt : |(q : ℝ)| * |ξ - (r : ℝ)| < 1 := by
        calc |(q : ℝ)| * |ξ - (r : ℝ)|
            = |(q : ℝ) * ξ - (round ((q : ℝ) * ξ) : ℝ)| := by
              rw [hround_eq, ← mul_sub, abs_mul]
          _ = _root_.Real.distInt ((q : ℝ) * ξ) := (_root_.Real.distInt_def _).symm
          _ < |(q : ℝ)| ^ (-1 - ε) := hlt
          _ ≤ |(q : ℝ)| ^ (0 : ℝ) := _root_.Real.rpow_le_rpow_of_exponent_le hq_ge (by linarith)
          _ = 1 := _root_.Real.rpow_zero _
      have habs_lt : |(q : ℝ)| < |ξ - (r : ℝ)|⁻¹ := by
        calc |(q : ℝ)| = (|(q : ℝ)| * |ξ - (r : ℝ)|) * |ξ - (r : ℝ)|⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hdist_pos.ne', mul_one]
          _ < 1 * |ξ - (r : ℝ)|⁻¹ := mul_lt_mul_of_pos_right hmul_lt (inv_pos.mpr hdist_pos)
          _ = |ξ - (r : ℝ)|⁻¹ := one_mul _
      have habs_B : |(q : ℝ)| < (B : ℝ) := by
        have hceil := Nat.le_ceil (|ξ - (r : ℝ)|⁻¹)
        dsimp only [B]
        push_cast
        linarith
      have habs_int : |q| < (B : ℤ) := by exact_mod_cast habs_B
      exact abs_lt.mp habs_int
    refine (hR_fin.biUnion fun r _ ↦ hQ_fin r).subset ?_
    rintro q ⟨hq0, _, hlt⟩
    let p : ℤ := round ((q : ℝ) * ξ)
    let r : ℚ := (p : ℚ) / (q : ℚ)
    refine Set.mem_iUnion₂.mpr ⟨r, ?_, hq0, hlt, rfl⟩
    by_cases hH : Height.mulHeight₁ r ≤ C
    · exact Or.inl hH
    right; push Not at hH
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    have hq_pos : 0 < |(q : ℝ)| := zero_lt_one.trans_le hq_ge
    have hp_le : |(p : ℝ)| ≤ (|ξ| + 1) * |(q : ℝ)| := by
      have hhalf : |(q : ℝ) * ξ - (p : ℝ)| ≤ 1 / 2 := by
        simpa [_root_.Real.distInt_def, p] using _root_.Real.distInt_le_half ((q : ℝ) * ξ)
      have htri : |(p : ℝ)| ≤ |(q : ℝ) * ξ| + |(q : ℝ) * ξ - (p : ℝ)| := by
        calc |(p : ℝ)| = |((q : ℝ) * ξ) - ((q : ℝ) * ξ - (p : ℝ))| := by ring_nf
          _ ≤ |(q : ℝ) * ξ| + |(q : ℝ) * ξ - (p : ℝ)| := abs_sub _ _
      rw [abs_mul] at htri
      nlinarith
    have hHr_le : Height.mulHeight₁ r ≤ (|ξ| + 1) * |(q : ℝ)| := by
      refine (Rat.mulHeight₁_intCast_div_le p hq0).trans (max_le hp_le ?_)
      exact le_mul_of_one_le_left hq_pos.le (by linarith [abs_nonneg ξ])
    have hHr_pos : 0 < Height.mulHeight₁ r := Height.mulHeight₁_pos r
    have hC_lt : (|ξ| + 1) ^ (2 + ε) < Height.mulHeight₁ r ^ (ε / 2) := by
      have h1 : (|ξ| + 1) ^ (2 + ε) = C ^ (ε / 2) := by
        dsimp only [C]
        rw [← _root_.Real.rpow_mul (by positivity),
          show (2 + ε) / (ε / 2) * (ε / 2) = 2 + ε by field_simp [hε.ne']]
      exact h1 ▸ _root_.Real.rpow_lt_rpow (by positivity) hH (half_pos hε)
    have hdiff_r : |(r : ℝ) - ξ| = _root_.Real.distInt ((q : ℝ) * ξ) / |(q : ℝ)| := by
      rw [_root_.Real.distInt_def]
      have hcast : (r : ℝ) - ξ = -(((q : ℝ) * ξ - (p : ℝ)) / (q : ℝ)) := by
        dsimp only [r]
        push_cast
        field_simp [Int.cast_ne_zero.mpr hq0]
        ring
      rw [hcast, abs_neg, abs_div]
    change |(r : ℝ) - ξ| ≤ Height.mulHeight₁ r ^ (-(2 + ε / 2))
    rw [hdiff_r]
    have hlt_q : _root_.Real.distInt ((q : ℝ) * ξ) / |(q : ℝ)| < |(q : ℝ)| ^ (-2 - ε) := by
      rw [div_lt_iff₀ hq_pos]
      refine hlt.trans_eq ?_
      rw [← _root_.Real.rpow_add_one hq_pos.ne']
      ring_nf
    refine hlt_q.le.trans ?_
    have hq_inv : |(q : ℝ)|⁻¹ ≤ (|ξ| + 1) / Height.mulHeight₁ r := by
      rw [le_div_iff₀ hHr_pos, inv_mul_le_iff₀ hq_pos]
      linarith
    calc |(q : ℝ)| ^ (-2 - ε)
        = (|(q : ℝ)|⁻¹) ^ (2 + ε) := by
          rw [← _root_.Real.rpow_neg_one, ← _root_.Real.rpow_mul hq_pos.le]
          ring_nf
      _ ≤ ((|ξ| + 1) / Height.mulHeight₁ r) ^ (2 + ε) :=
          _root_.Real.rpow_le_rpow (inv_nonneg.mpr hq_pos.le) hq_inv (by linarith)
      _ = (|ξ| + 1) ^ (2 + ε) / Height.mulHeight₁ r ^ (2 + ε) :=
          _root_.Real.div_rpow (by positivity) hHr_pos.le _
      _ ≤ Height.mulHeight₁ r ^ (ε / 2) / Height.mulHeight₁ r ^ (2 + ε) :=
          div_le_div_of_nonneg_right hC_lt.le (_root_.Real.rpow_nonneg hHr_pos.le _)
      _ = Height.mulHeight₁ r ^ (-(2 + ε / 2)) := by
          rw [← _root_.Real.rpow_sub hHr_pos]
          ring_nf

end PaperLib.Real

section EmbeddingHelpers

private lemma linearIndependent_option_embeddings {L : Type*} [Field L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι L) (hM : M.det ≠ 0) (c : ι → L) :
    LinearIndependent L fun k : Option ι ↦
      match k with
      | none => LinearMap.proj (R := L) (φ := fun _ : Option ι ↦ L) none -
          ∑ j : ι, c j • LinearMap.proj (R := L) (φ := fun _ : Option ι ↦ L) (some j)
      | some i =>
          ∑ j : ι, M i j • LinearMap.proj (R := L) (φ := fun _ : Option ι ↦ L) (some j) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun coeff hc k ↦ ?_
  rw [Fintype.sum_option] at hc
  have hnone : coeff none = 0 := by
    have h0 := LinearMap.congr_fun hc (Pi.single none (1 : L))
    simpa [Pi.single_apply] using h0
  cases k with
  | none => exact hnone
  | some i =>
    rw [hnone, zero_smul, zero_add] at hc
    have hmul : (Matrix.transpose M).mulVec (fun j : ι ↦ coeff (some j)) = 0 := by
      ext j
      have hj := LinearMap.congr_fun hc (Pi.single (some j) (1 : L))
      simpa [Matrix.mulVec, dotProduct, mul_comm, Pi.single_apply] using hj
    have hMT : (Matrix.transpose M).det ≠ 0 := by rwa [Matrix.det_transpose]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hMT hmul) i

end EmbeddingHelpers

namespace PaperLib.IntermediateField

/-- The real modulus `|(x : ℝ)|` of an element `x` of a finite intermediate field `F ≤ ℝ` over
`ℚ` is bounded by `NumberField.absMulHeight₁ (x : ℝ) ^ Module.finrank ℚ F`. -/
theorem abs_le_absMulHeight₁_pow {F : _root_.IntermediateField ℚ ℝ} [FiniteDimensional ℚ F]
    (x : F) : |(x : ℝ)| ≤ _root_.NumberField.absMulHeight₁ (x : ℝ) ^ Module.finrank ℚ F := by
  have : _root_.NumberField F := {}
  let v₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp F.val)
  have hv₀ : v₀ x = |(x : ℝ)| := by simp [v₀, InfinitePlace.apply, Complex.norm_real]
  have h1 : |(x : ℝ)| ≤ Height.mulHeight₁ x :=
    hv₀ ▸ (le_max_left _ _).trans (InfinitePlace.max_apply_one_le_mulHeight₁ v₀ x)
  have h2 : Height.mulHeight₁ x =
    _root_.NumberField.absMulHeight₁ (x : ℝ) ^ Module.finrank ℚ F := by
    have hmap : _root_.NumberField.absMulHeight₁ (x : ℝ) = _root_.NumberField.absMulHeight₁ x := by
      simpa using _root_.NumberField.absMulHeight₁_map F.val.toRingHom x
    rw [hmap, _root_.NumberField.absMulHeight₁_eq_rpow x, ← _root_.Real.rpow_natCast,
      ← _root_.Real.rpow_mul (Height.mulHeight₁_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), _root_.Real.rpow_one]
  exact h1.trans_eq h2

/-- Every finite intermediate field `K₀ ≤ ℝ` over `ℚ` embeds into a finite Galois intermediate
field `L ≤ ℂ` over `ℚ`, and has only finitely many subfields `F ≤ K₀`. -/
theorem exists_galois_closure_of_finiteDimensional (K₀ : _root_.IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K₀] :
    ∃ (L : _root_.IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (ι : K₀ →ₐ[ℚ] L), (∀ x : K₀, ((ι x : L) : ℂ) = (x : ℝ)) ∧
        ({F : _root_.IntermediateField ℚ ℝ | F ≤ K₀}).Finite := by
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element ℚ K₀
  let P : ℚ[X] := minpoly ℚ (α : ℝ)
  have hα_int : IsIntegral ℚ (α : ℝ) := (Algebra.IsIntegral.isIntegral α).map K₀.val
  have hP_ne : P ≠ 0 := minpoly.ne_zero hα_int
  let L : _root_.IntermediateField ℚ ℂ := _root_.IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hSplit : P.IsSplittingField ℚ L :=
    _root_.IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hL_fin : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L P
  have hL_norm : Normal ℚ L := Normal.of_isSplittingField P
  have hL_gal : IsGalois ℚ L := {}
  let ψ : K₀ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom.comp K₀.val
  have hα_root : ψ α ∈ P.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hP_ne, ?_⟩
    have h1 : Polynomial.aeval (α : ℝ) P = 0 := minpoly.aeval ℚ (α : ℝ)
    have h2 : Polynomial.aeval (Complex.ofRealHom (α : ℝ)) P =
        Complex.ofRealHom (Polynomial.aeval (α : ℝ) P) :=
      Polynomial.aeval_algHom_apply Complex.ofRealHom.toRatAlgHom (α : ℝ) P
    change Polynomial.aeval (Complex.ofRealHom (α : ℝ)) P = 0
    rw [h2, h1, map_zero]
  have hα_mem : α ∈ L.comap ψ := _root_.IntermediateField.subset_adjoin ℚ (P.rootSet ℂ) hα_root
  have hcomap_top : L.comap ψ = ⊤ :=
    top_le_iff.mp (hα_prim ▸ _root_.IntermediateField.adjoin_simple_le_iff.mpr hα_mem)
  have hK₀_mem (x : K₀) : ((x : ℝ) : ℂ) ∈ L := by
    have hx : x ∈ L.comap ψ := by rw [hcomap_top]; exact _root_.IntermediateField.mem_top
    exact hx
  let ι : K₀ →ₐ[ℚ] L :=
    { toFun := fun x ↦ ⟨((x : ℝ) : ℂ), hK₀_mem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      commutes' := fun r ↦ Subtype.ext (by simp) }
  have : Algebra.IsAlgebraic ℚ K₀ := Algebra.IsAlgebraic.of_finite ℚ K₀
  have hfin_K₀ : Finite (_root_.IntermediateField ℚ K₀) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K₀ ⟨α, hα_prim⟩
  have hSub_fin : ({F : _root_.IntermediateField ℚ ℝ | F ≤ K₀}).Finite := by
    let f : _root_.IntermediateField ℚ ℝ → _root_.IntermediateField ℚ K₀ := fun F ↦ F.comap K₀.val
    have hinj : Set.InjOn f {F : _root_.IntermediateField ℚ ℝ | F ≤ K₀} := by
      intro F₁ hF₁ F₂ hF₂ heq
      ext x
      constructor
      · intro hx
        have hx' : (⟨x, hF₁ hx⟩ : K₀) ∈ f F₁ := hx
        rwa [heq] at hx'
      · intro hx
        have hx' : (⟨x, hF₂ hx⟩ : K₀) ∈ f F₂ := hx
        rwa [← heq] at hx'
    exact (Set.toFinite (Set.univ : Set (_root_.IntermediateField ℚ K₀))).of_injOn
      (fun _ _ ↦ Set.mem_univ _) hinj
  exact ⟨L, hL_fin, hL_gal, ι, fun _ ↦ rfl, hSub_fin⟩

/-- For an intermediate field `F ≤ ℝ` with `[FiniteDimensional ℚ F]` embedded via `ι_F : F →ₐ[ℚ] L`
into a finite Galois field `L ≤ ℂ`, constructs an enumeration `e` of `F →ₐ[ℚ] L` by the integral
basis index `Module.Free.ChooseBasisIndex ℤ (𝓞 F)`, Galois extensions `τ : (F →ₐ[ℚ] L) → Gal(L/ℚ)`,
and the inverse embedding matrix `M_inv` satisfying the trace, norm, basis-coordinate, linear
independence, and non-pseudo-Pisot conjugate properties. -/
theorem exists_embeddings_matrix_and_extensions (F : _root_.IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ F] (L : _root_.IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    [IsGalois ℚ L] (ι_F : F →ₐ[ℚ] L) (hι_F : ∀ x : F, ((ι_F x : L) : ℂ) = (x : ℝ)) :
    have : _root_.NumberField F := {}
    let ι_idx := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
    let b : Basis ι_idx ℚ F := _root_.NumberField.integralBasis F
    ∃ (e : ι_idx ≃ (F →ₐ[ℚ] L)) (τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L))
      (M_inv : Matrix ι_idx ι_idx L),
      (∀ ψ : F →ₐ[ℚ] L, ∀ x : F, τ ψ (ι_F x) = ψ x) ∧
      (∀ x : F, algebraMap ℚ L (Algebra.trace ℚ F x) = ∑ ψ : F →ₐ[ℚ] L, ψ x) ∧
      (∀ x : F, algebraMap ℚ L (Algebra.norm ℚ x) = ∏ ψ : F →ₐ[ℚ] L, ψ x) ∧
      (∀ y : F, ∀ j : ι_idx, algebraMap ℚ L (b.repr y j) = ∑ k : ι_idx, M_inv j k * (e k) y) ∧
      (∀ c : ι_idx → L, LinearIndependent L fun k : Option ι_idx ↦
        match k with
        | none => LinearMap.proj (R := L) (φ := fun _ : Option ι_idx ↦ L) none -
            ∑ j : ι_idx, c j • LinearMap.proj (R := L) (φ := fun _ : Option ι_idx ↦ L) (some j)
        | some i => ∑ j : ι_idx, ((e i) (b j)) •
            LinearMap.proj (R := L) (φ := fun _ : Option ι_idx ↦ L) (some j)) ∧
      (∀ x : F, _root_.IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ → 1 < |(x : ℝ)| →
        (∃ p : ℤ, Algebra.trace ℚ F x = (p : ℚ)) → ¬ IsPseudoPisot (x : ℝ) →
        ∃ ψ : F →ₐ[ℚ] L, ψ ≠ ι_F ∧ 1 ≤ ‖((ψ x : L) : ℂ)‖) := by
  classical
  have : _root_.NumberField F := {}
  have : _root_.NumberField L := {}
  have : Nonempty (F →ₐ[ℚ] L) := ⟨ι_F⟩
  let ι_idx := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b : Basis ι_idx ℚ F := _root_.NumberField.integralBasis F
  have hcard_L : Fintype.card (F →ₐ[ℚ] L) = Module.finrank ℚ F := AlgHom.card_of_normal
  have hcard_ℂ : Fintype.card (F →ₐ[ℚ] ℂ) = Module.finrank ℚ F := AlgHom.card ℚ F ℂ
  have hcard_idx : Fintype.card ι_idx = Fintype.card (F →ₐ[ℚ] L) := by
    rw [hcard_L, ← Module.finrank_eq_card_chooseBasisIndex, _root_.NumberField.RingOfIntegers.rank]
  let e : ι_idx ≃ (F →ₐ[ℚ] L) := Fintype.equivOfCardEq hcard_idx
  let to_ℂ : (F →ₐ[ℚ] L) → (F →ₐ[ℚ] ℂ) := fun ψ ↦ (L.val.toRatAlgHom).comp ψ
  have hto_ℂ_inj : Function.Injective to_ℂ :=
    fun ψ₁ ψ₂ h ↦ AlgHom.ext fun x ↦ Subtype.ext (AlgHom.congr_fun h x)
  let equiv_ℂ : (F →ₐ[ℚ] L) ≃ (F →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective to_ℂ ((Fintype.bijective_iff_injective_and_card to_ℂ).mpr
      ⟨hto_ℂ_inj, hcard_L.trans hcard_ℂ.symm⟩)
  let τ : (F →ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) := fun ψ ↦
    if ψ = ι_F then AlgEquiv.refl
    else (ι_F.equivFieldRange.symm.trans ψ.equivFieldRange).liftNormal L
  have hτ_apply (ψ : F →ₐ[ℚ] L) (x : F) : τ ψ (ι_F x) = ψ x := by
    dsimp only [τ]
    split_ifs with h
    · subst h; simp
    · exact AlgHom.liftNormal_equivFieldRange_apply ι_F ψ x
  have htrace (x : F) : algebraMap ℚ L (Algebra.trace ℚ F x) = ∑ ψ : F →ₐ[ℚ] L, ψ x := by
    apply Subtype.ext
    have h1 := _root_.trace_eq_sum_embeddings (K := ℚ) ℂ (x := x)
    rw [← Equiv.sum_comp equiv_ℂ] at h1
    simpa [equiv_ℂ, to_ℂ] using h1
  have hnorm (x : F) : algebraMap ℚ L (Algebra.norm ℚ x) = ∏ ψ : F →ₐ[ℚ] L, ψ x := by
    apply Subtype.ext
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← Equiv.prod_comp equiv_ℂ] at h1
    simpa [equiv_ℂ, to_ℂ] using h1
  let M : Matrix ι_idx ι_idx L := Matrix.of fun i j ↦ (e i) (b j)
  have hM_det : M.det ≠ 0 := by
    intro h0
    let e_ℂ : ι_idx ≃ (F →ₐ[ℚ] ℂ) := e.trans equiv_ℂ
    have hmat : Matrix.transpose (M.map L.val.toRingHom) =
        Algebra.embeddingsMatrixReindex ℚ ℂ b e_ℂ := by
      ext j i
      simp [M, Algebra.embeddingsMatrixReindex, e_ℂ, equiv_ℂ, to_ℂ]
    have hdiscr : algebraMap ℚ ℂ (Algebra.discr ℚ b) = 0 := by
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e_ℂ, ← hmat,
        Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero,
        zero_pow two_ne_zero]
    have hdiscr_ne : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
    exact hdiscr_ne ((map_eq_zero_iff (algebraMap ℚ ℂ)
      (RingHom.injective (algebraMap ℚ ℂ))).mp hdiscr)
  have hM_unit : IsUnit M.det := Ne.isUnit hM_det
  let M_inv : Matrix ι_idx ι_idx L := M⁻¹
  have hcoord (y : F) (j : ι_idx) :
      algebraMap ℚ L (b.repr y j) = ∑ k : ι_idx, M_inv j k * (e k) y := by
    have hmul : M.mulVec (fun i ↦ algebraMap ℚ L (b.repr y i)) = fun k ↦ (e k) y := by
      ext k
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      conv_rhs => rw [← b.sum_repr y]
      congr 1
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
    have hinv : M_inv.mulVec (fun k ↦ (e k) y) = fun i ↦ algebraMap ℚ L (b.repr y i) := by
      rw [← hmul, Matrix.mulVec_mulVec]
      change (M⁻¹ * M).mulVec _ = _
      rw [Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
    exact (congrFun hinv j).symm
  have hpisot (x : F) (hx_top : _root_.IntermediateField.adjoin ℚ ({x} : Set F) = ⊤)
      (hx1 : 1 < |(x : ℝ)|) (htr : ∃ p : ℤ, Algebra.trace ℚ F x = (p : ℚ))
      (hnot : ¬ IsPseudoPisot (x : ℝ)) :
      ∃ ψ : F →ₐ[ℚ] L, ψ ≠ ι_F ∧ 1 ≤ ‖((ψ x : L) : ℂ)‖ := by
    have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hxR_alg : IsAlgebraic ℚ (x : ℝ) := (hx_int.map F.val).isAlgebraic
    have hmin_eq : minpoly ℚ (x : ℝ) = minpoly ℚ x :=
      minpoly.algHom_eq F.val F.val.injective x
    have hF_eq : ℚ⟮(x : ℝ)⟯ = F := by
      refine le_antisymm (_root_.IntermediateField.adjoin_simple_le_iff.mpr x.2) fun y hy ↦ ?_
      let E : _root_.IntermediateField ℚ F := ℚ⟮(x : ℝ)⟯.comap F.val
      have hx_mem : x ∈ E := _root_.IntermediateField.mem_adjoin_simple_self ℚ (x : ℝ)
      have htop_le : ⊤ ≤ E := hx_top ▸ _root_.IntermediateField.adjoin_simple_le_iff.mpr hx_mem
      exact htop_le (x := ⟨y, hy⟩) _root_.IntermediateField.mem_top
    let e_adj : ℚ⟮(x : ℝ)⟯ ≃ₐ[ℚ] F :=
      { toFun := fun z ↦ ⟨z.1, (SetLike.ext_iff.mp hF_eq z.1).mp z.2⟩
        invFun := fun z ↦ ⟨z.1, (SetLike.ext_iff.mp hF_eq z.1).mpr z.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        commutes' := fun _ ↦ Subtype.ext rfl }
    have htr_adj : ∃ p : ℤ,
        Algebra.trace ℚ ℚ⟮(x : ℝ)⟯
          ⟨(x : ℝ), _root_.IntermediateField.mem_adjoin_simple_self ℚ (x : ℝ)⟩ = (p : ℚ) := by
      rcases htr with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [← hp]
      exact (Algebra.trace_eq_of_algEquiv e_adj
        ⟨(x : ℝ), _root_.IntermediateField.mem_adjoin_simple_self ℚ (x : ℝ)⟩).symm
    have hcond : ¬ (IsAlgebraic ℚ (x : ℝ) ∧ 1 < |(x : ℝ)| ∧
        (∀ z ∈ (minpoly ℚ (x : ℝ)).aroots ℂ, z ≠ ((x : ℝ) : ℂ) → ‖z‖ < 1) ∧
        ∃ p : ℤ, Algebra.trace ℚ ℚ⟮(x : ℝ)⟯
          ⟨(x : ℝ), _root_.IntermediateField.mem_adjoin_simple_self ℚ (x : ℝ)⟩ = (p : ℚ)) := by
      rwa [← isPseudoPisot_iff_trace]
    have hex_z : ∃ z ∈ (minpoly ℚ (x : ℝ)).aroots ℂ, z ≠ ((x : ℝ) : ℂ) ∧ 1 ≤ ‖z‖ := by
      by_contra hno
      push Not at hno
      exact hcond ⟨hxR_alg, hx1, hno, htr_adj⟩
    obtain ⟨z, hz_mem, hz_ne, hz_norm⟩ := hex_z
    let f : (F →ₐ[ℚ] L) → ℂ := fun ψ ↦ ((ψ x : L) : ℂ)
    have hf_inj : Function.Injective f := by
      intro ψ₁ ψ₂ heq
      have hψx : ψ₁ x = ψ₂ x := Subtype.ext heq
      let E : _root_.IntermediateField ℚ F :=
        { AlgHom.equalizer ψ₁ ψ₂ with
          inv_mem' := fun y hy ↦ by
            change ψ₁ y⁻¹ = ψ₂ y⁻¹
            rw [map_inv₀, map_inv₀, hy] }
      have hle : ⊤ ≤ E := hx_top ▸ _root_.IntermediateField.adjoin_simple_le_iff.mpr hψx
      exact AlgHom.ext fun y ↦ hle _root_.IntermediateField.mem_top
    have hf_sub : Finset.univ.image f ⊆ ((minpoly ℚ (x : ℝ)).aroots ℂ).toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ψ, -, rfl⟩
      rw [Multiset.mem_toFinset, hmin_eq, Polynomial.mem_aroots]
      refine ⟨minpoly.ne_zero hx_int, ?_⟩
      have h1 : Polynomial.aeval (((ψ x : L) : ℂ)) (minpoly ℚ x) =
          L.val.toRatAlgHom (ψ (Polynomial.aeval x (minpoly ℚ x))) := by
        exact Polynomial.aeval_algHom_apply ((L.val.toRatAlgHom).comp ψ) x (minpoly ℚ x)
      rw [h1, minpoly.aeval, map_zero, map_zero]
    have hnodup : ((minpoly ℚ (x : ℝ)).aroots ℂ).Nodup :=
      Polynomial.nodup_roots ((minpoly.irreducible hxR_alg.isIntegral).separable.map)
    have hcard_eq :
        (Finset.univ.image f).card = ((minpoly ℚ (x : ℝ)).aroots ℂ).toFinset.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_L,
        Multiset.toFinset_card_of_nodup hnodup,
        ← (IsAlgClosed.splits ((minpoly ℚ (x : ℝ)).map (algebraMap ℚ ℂ))).natDegree_eq_card_roots,
        Polynomial.natDegree_map, hmin_eq, ← _root_.IntermediateField.adjoin.finrank hx_int]
      have htop_fin : Module.finrank ℚ (_root_.IntermediateField.adjoin ℚ ({x} : Set F)) =
          Module.finrank ℚ F := by
        rw [hx_top]
        exact LinearEquiv.finrank_eq _root_.IntermediateField.topEquiv.toLinearEquiv
      exact htop_fin.symm
    have hset_eq : Finset.univ.image f = ((minpoly ℚ (x : ℝ)).aroots ℂ).toFinset :=
      Finset.eq_of_subset_of_card_le hf_sub hcard_eq.ge
    have hz_img : z ∈ Finset.univ.image f := hset_eq ▸ Multiset.mem_toFinset.mpr hz_mem
    rcases Finset.mem_image.mp hz_img with ⟨ψ, -, rfl⟩
    refine ⟨ψ, fun hψ_eq ↦ hz_ne ?_, hz_norm⟩
    dsimp only [f]
    rw [hψ_eq]
    exact hι_F x
  exact ⟨e, τ, M_inv, hτ_apply, htrace, hnorm, hcoord,
    fun c ↦ linearIndependent_option_embeddings M hM_det c, hpisot⟩

end PaperLib.IntermediateField
