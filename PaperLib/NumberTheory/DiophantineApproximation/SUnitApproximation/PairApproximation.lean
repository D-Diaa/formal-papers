module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Rational S-Unit Pairs Near Integers

For a finitely generated multiplicative subgroup $\Gamma \le \mathbb{Q}^\times$, fixed nonzero
rationals $\alpha_1, \alpha_2 \in \mathbb{Q}^\times$, and $\varepsilon > 0$, this module proves the
finiteness of sets $\mathcal{N} \subseteq \Gamma \times \Gamma$ of ratio-distinct pairs $(u_1, u_2)$
satisfying $|u_1| \ge 1$, $|u_2| \ge 1$, and
$$0 < \|\alpha_1 u_1 + \alpha_2 u_2\| < (H(u_1) H(u_2))^{-\varepsilon},$$
via the three-variable $S$-adic Schmidt Subspace Theorem and Ridout's theorem over $\mathbb{Q}$.
From finiteness we deduce that any infinite candidate family satisfying the same hypotheses
without strict positivity has $\alpha_1 u_1 + \alpha_2 u_2 \in \mathbb{Z}$ for infinitely many
pairs, paired with two explicit hypothesis-sharpness counterexamples in
$\langle 2, 3 \rangle \le \mathbb{Q}^\times$ demonstrating that neither the positivity condition
$0 < \|\alpha_1 u_1 + \alpha_2 u_2\|$ nor the archimedean lower bounds $|u_i| \ge 1$ can be
omitted.

## Main declarations

- `PaperLib.Rat.finite_sUnit_pairs_distInt_lt`: finiteness of ratio-injective sets of rational
  $S$-unit pairs with $|u_i| \ge 1$ and
  $0 < \|\alpha_1 u_1 + \alpha_2 u_2\| < (H(u_1) H(u_2))^{-\varepsilon}$.
- `PaperLib.Rat.infinite_sUnit_pairs_sum_int_of_infinite`: integrality corollary showing that
  infinitely many pairs in an infinite family without $0 < \|\alpha_1 u_1 + \alpha_2 u_2\|$ satisfy
  $\alpha_1 u_1 + \alpha_2 u_2 \in \mathbb{Z}$.
- `PaperLib.Rat.infinite_twoThree_pairs_distInt_zero_not_int`: sharpness counterexample showing that
  without $0 < \|u_1 + u_2\|$, the family $(3^m / 2, 3^{2m} / 2)$ ($m \ge 1$) in
  $\langle 2, 3 \rangle$ is infinite, ratio-distinct in both orders, and has $\|u_1 + u_2\| = 0$,
  yet no entry lies in $\mathbb{Z}$.
- `PaperLib.Rat.infinite_twoThree_pairs_lt_one_distInt_pos`: sharpness counterexample showing that
  without $|u_2| \ge 1$, the family $(3, 2^{-m})$ ($m \ge 4$) in $\langle 2, 3 \rangle$ is
  infinite, ratio-distinct, and satisfies $0 < \|u_1 + u_2\| < (H(u_1) H(u_2))^{-1/2}$.

## References

- P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic number:
  Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004), 175–191.
  DOI `10.1007/bf02392563`.
- H. P. Schlickewei, *The $p$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. **29** (1977),
  267–270. DOI `10.1007/bf01220404`.
- J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University
  Press, 2015. ISBN `9781316160749`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001.
  ISBN `9780521846158`.
-/

public section

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField
open scoped NumberField

section Helpers

private lemma exists_finset_le_sUnit_of_fg {Γ : Subgroup ℚˣ} (hΓ : Γ.FG) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)),
      Γ ≤ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (Subgroup.fg_iff Γ).mp hΓ
  have hsupp (g : ℚˣ) : {v : HeightOneSpectrum (𝓞 ℚ) | FinitePlace.mk v (g : ℚ) ≠ 1}.Finite :=
    ((FinitePlace.hasFiniteMulSupport g.ne_zero).preimage
      (FinitePlace.equivHeightOneSpectrum (K := ℚ)).symm.injective.injOn).subset
      fun v hv ↦ by simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using hv
  refine ⟨hGfin.toFinset.biUnion fun g ↦ (hsupp g).toFinset, ?_⟩
  rw [← hG, Subgroup.closure_le]
  intro g hg; rw [SetLike.mem_coe, Set.mem_unit_iff_finitePlace]; intro v hv; by_contra hne
  exact hv (Finset.mem_biUnion.mpr ⟨g, hGfin.mem_toFinset.mpr hg, (hsupp g).mem_toFinset.mpr hne⟩)

private lemma finitePlace_val_ne_infinitePlace (v : FinitePlace ℚ) :
    v.1 ≠ Rat.infinitePlace.1 := fun heq ↦ by
  have h2 : v.1 (2 : ℚ) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show Rat.infinitePlace (2 : ℚ) = 2 by simp]

private lemma finitePlace_apply_intCast_le_one (v : FinitePlace ℚ) (n : ℤ) : v (n : ℚ) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := v.add_le
  exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

private lemma ratInfinitePlace_apply_real (q : ℚ) : Rat.infinitePlace q = |(q : ℝ)| := by
  rw [Rat.infinitePlace_apply, Rat.cast_abs]

private lemma abs_mul_prod_finitePlace_eq_one [DecidableEq (FinitePlace ℚ)]
    {S₀ : Finset (HeightOneSpectrum (𝓞 ℚ))} {u : ℚˣ}
    (hu : u ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    |((u : ℚ) : ℝ)| * (∏ v ∈ S₀.image FinitePlace.mk, v (u : ℚ)) = 1 := by
  have hprod := NumberField.prod_abs_eq_one_of_mem_unit S₀ hu
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, ratInfinitePlace_apply_real] at hprod
  rwa [Finset.prod_image fun _ _ _ _ h ↦ FinitePlace.mk_eq_iff.mp h]

private lemma mem_unit_num_and_den {S₀ : Finset (HeightOneSpectrum (𝓞 ℚ))} {u : ℚˣ}
    (hu : u ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    let q : ℚ := (u : ℚ)
    Units.mk0 (q.num : ℚ) (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)) ∈
      (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧
    Units.mk0 (q.den : ℚ) (Nat.cast_ne_zero.mpr q.den_nz) ∈
      (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  intro q
  have hboth : ∀ w ∉ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))),
      FinitePlace.mk w (q.num : ℚ) = 1 ∧ FinitePlace.mk w (q.den : ℚ) = 1 := fun w hw ↦ by
    set v : FinitePlace ℚ := FinitePlace.mk w
    have hvq : v q = 1 := (Set.mem_unit_iff_finitePlace _ u).mp hu w hw
    have hint (n : ℤ) : v (n : ℚ) ≤ 1 := finitePlace_apply_intCast_le_one v n
    have hnum_le : v (q.num : ℚ) ≤ 1 := hint q.num
    have heq : v (q.num : ℚ) = v (q.den : ℚ) := by
      have hmul := congrArg v (Rat.mul_den_eq_num q)
      rwa [map_mul, hvq, one_mul, eq_comm] at hmul
    obtain ⟨a, b, hab⟩ := Rat.isCoprime_num_den q
    have habQ : (a : ℚ) * (q.num : ℚ) + (b : ℚ) * (q.den : ℚ) = 1 := by exact_mod_cast hab
    have hge : 1 ≤ v (q.num : ℚ) := by
      calc (1 : ℝ) = v 1 := (map_one v).symm
        _ = v ((a : ℚ) * (q.num : ℚ) + (b : ℚ) * (q.den : ℚ)) := congrArg v habQ.symm
        _ ≤ max (v ((a : ℚ) * (q.num : ℚ))) (v ((b : ℚ) * (q.den : ℚ))) := v.add_le _ _
        _ ≤ v (q.num : ℚ) := by
            rw [map_mul, map_mul, ← heq]
            exact max_le (mul_le_of_le_one_left (apply_nonneg v _) (hint a))
              (mul_le_of_le_one_left (apply_nonneg v _) (hint b))
    have hnum_eq : v (q.num : ℚ) = 1 := le_antisymm hnum_le hge
    exact ⟨hnum_eq, heq ▸ hnum_eq⟩
  exact ⟨(Set.mem_unit_iff_finitePlace _ _).mpr fun w hw ↦ (hboth w hw).1,
    (Set.mem_unit_iff_finitePlace _ _).mpr fun w hw ↦ (hboth w hw).2⟩

private lemma prod_padicNorm_num_mul_den_of_mem_unit (S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {u : ℚˣ} (hu : u ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    let q : ℚ := (u : ℚ)
    let S : Finset ℕ := S₀.image fun w ↦ (Rat.HeightOneSpectrum.primesEquiv w : ℕ)
    (∏ p ∈ S, (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ)) =
      (|(q.num : ℝ)| * (q.den : ℝ))⁻¹ := by
  intro q S
  obtain ⟨hu_num, hu_den⟩ := mem_unit_num_and_den hu
  have hp_num := NumberField.prod_abs_eq_one_of_mem_unit S₀ hu_num
  have hp_den := NumberField.prod_abs_eq_one_of_mem_unit S₀ hu_den
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, Units.val_mk0, ratInfinitePlace_apply_real, Rat.cast_intCast] at hp_num
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, Units.val_mk0, ratInfinitePlace_apply_real, Rat.cast_natCast, Nat.abs_cast] at hp_den
  have hinj : (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).InjOn
      (fun w ↦ (Rat.HeightOneSpectrum.primesEquiv w : ℕ)) :=
    fun _ _ _ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have hconv (r : ℚ) :
      (∏ w ∈ S₀, FinitePlace.mk w r) =
        ∏ w ∈ S₀, (padicNorm (Rat.HeightOneSpectrum.primesEquiv w : ℕ) r : ℝ) :=
    Finset.prod_congr rfl fun w _ ↦ by
      simpa [FinitePlace.maximalIdeal_mk] using
        NumberField.FinitePlace.apply_eq_padicNorm (FinitePlace.mk w) r
  rw [Finset.prod_image hinj, Finset.prod_mul_distrib, ← hconv (q.num : ℚ), ← hconv (q.den : ℚ)]
  refine eq_inv_of_mul_eq_one_right ?_
  calc (|(q.num : ℝ)| * (q.den : ℝ)) *
        ((∏ w ∈ S₀, FinitePlace.mk w (q.num : ℚ)) * ∏ w ∈ S₀, FinitePlace.mk w (q.den : ℚ))
      = (|(q.num : ℝ)| * ∏ w ∈ S₀, FinitePlace.mk w (q.num : ℚ)) *
          ((q.den : ℝ) * ∏ w ∈ S₀, FinitePlace.mk w (q.den : ℚ)) := by ring
    _ = 1 * 1 := by rw [hp_num, hp_den]
    _ = 1 := mul_one 1

private lemma linearIndependent_sub_two_proj_fin_three (α₁ α₂ : ℚ) :
    LinearIndependent ℚ
      (![LinearMap.proj (R := ℚ) (0 : Fin 3) - α₁ • LinearMap.proj (R := ℚ) (1 : Fin 3) -
          α₂ • LinearMap.proj (R := ℚ) (2 : Fin 3),
        LinearMap.proj (R := ℚ) (1 : Fin 3),
        LinearMap.proj (R := ℚ) (2 : Fin 3)] : Fin 3 → Dual ℚ (Fin 3 → ℚ)) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc0 : c 0 = 0 := by simpa [Fin.sum_univ_three] using LinearMap.congr_fun hc ![1, 0, 0]
    fin_cases i
    · exact hc0
    · simpa [Fin.sum_univ_three, hc0] using LinearMap.congr_fun hc ![α₁, 1, 0]
    · simpa [Fin.sum_univ_three, hc0] using LinearMap.congr_fun hc ![α₂, 0, 1]

private lemma linearIndependent_proj_fin_three :
    LinearIndependent ℚ
      (fun i : Fin 3 ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) i) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    fin_cases i
    · simpa [Fin.sum_univ_three] using LinearMap.congr_fun hc ![1, 0, 0]
    · simpa [Fin.sum_univ_three] using LinearMap.congr_fun hc ![0, 1, 0]
    · simpa [Fin.sum_univ_three] using LinearMap.congr_fun hc ![0, 0, 1]

private lemma approxProd_mul_mulHeight_cube_le_distInt
    [DecidableEq (FinitePlace ℚ)]
    {S₀ : Finset (HeightOneSpectrum (𝓞 ℚ))} {α₁ α₂ : ℚ}
    {L : AbsoluteValue ℚ ℝ → Fin 3 → Dual ℚ (Fin 3 → ℚ)}
    (hL_inf : L Rat.infinitePlace.1 =
      ![LinearMap.proj (R := ℚ) (0 : Fin 3) - α₁ • LinearMap.proj (R := ℚ) (1 : Fin 3) -
          α₂ • LinearMap.proj (R := ℚ) (2 : Fin 3),
        LinearMap.proj (R := ℚ) (1 : Fin 3),
        LinearMap.proj (R := ℚ) (2 : Fin 3)])
    (hL_fin : ∀ v : FinitePlace ℚ,
      L v.1 = fun i ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) i)
    {u₁ u₂ : ℚˣ}
    (hu₁ : u₁ ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ)
    (hu₂ : u₂ ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :
    let p₀ : ℤ := round ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ))
    let x : Fin 3 → ℚ := ![(p₀ : ℚ), (u₁ : ℚ), (u₂ : ℚ)]
    approxProd {Rat.infinitePlace} (S₀.image FinitePlace.mk) id L x * Height.mulHeight x ^ 3 ≤
      Real.distInt ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) := by
  intro p₀ x
  set Sfin : Finset (FinitePlace ℚ) := S₀.image FinitePlace.mk
  have hx_ne : x ≠ 0 := fun h ↦ u₁.ne_zero (congrFun h 1)
  have hsup_out (v : FinitePlace ℚ) (hv : v ∉ Sfin) : (⨆ j : Fin 3, v (x j)) = 1 := by
    have hv_max : v.maximalIdeal ∉ S₀ := fun hm ↦
      hv (v.mk_maximalIdeal ▸ Finset.mem_image_of_mem FinitePlace.mk hm)
    have hv0 : v (x 0) ≤ 1 := finitePlace_apply_intCast_le_one v p₀
    have hv1 : v (x 1) = 1 := by
      rw [← v.mk_maximalIdeal]
      exact (Set.mem_unit_iff_finitePlace _ u₁).mp hu₁ v.maximalIdeal hv_max
    have hv2 : v (x 2) = 1 := by
      rw [← v.mk_maximalIdeal]
      exact (Set.mem_unit_iff_finitePlace _ u₂).mp hu₂ v.maximalIdeal hv_max
    refine le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp [hv0, hv1, hv2]) ?_
    exact hv1 ▸ le_ciSup (f := fun j : Fin 3 ↦ v (x j)) (Finite.bddAbove_range _) 1
  have hHx : Height.mulHeight x =
      (⨆ j : Fin 3, Rat.infinitePlace (x j)) * ∏ v ∈ Sfin, ⨆ j : Fin 3, v (x j) := by
    rw [NumberField.mulHeight_eq hx_ne, Fintype.prod_subsingleton _ Rat.infinitePlace,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one]
    congr 1
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hnot
    exact hv (hsup_out v hnot)
  set Minf : ℝ := ⨆ j : Fin 3, Rat.infinitePlace (x j)
  have hMinf_pos : 0 < Minf := lt_of_lt_of_le
    (by rw [ratInfinitePlace_apply_real]; exact abs_pos.mpr (Rat.cast_ne_zero.mpr u₁.ne_zero))
    (le_ciSup (f := fun j : Fin 3 ↦ Rat.infinitePlace (x j)) (Finite.bddAbove_range _) 1)
  have hMv_pos (v : FinitePlace ℚ) : 0 < ⨆ j : Fin 3, v (x j) := lt_of_lt_of_le
    (v.1.pos u₁.ne_zero)
    (le_ciSup (f := fun j : Fin 3 ↦ v (x j)) (Finite.bddAbove_range _) 1)
  have hx0 : x 0 = (p₀ : ℚ) := rfl
  have hx1 : x 1 = (u₁ : ℚ) := rfl
  have hx2 : x 2 = (u₂ : ℚ) := rfl
  have hinf_cancel :
      (∏ i : Fin 3, Rat.infinitePlace.1 (L Rat.infinitePlace.1 i x) / Minf) * Minf ^ 3 =
        Real.distInt ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) *
          |((u₁ : ℚ) : ℝ)| * |((u₂ : ℚ) : ℝ)| := by
    let l₀ : Dual ℚ (Fin 3 → ℚ) :=
      LinearMap.proj (R := ℚ) (0 : Fin 3) - α₁ • LinearMap.proj (R := ℚ) (1 : Fin 3) -
        α₂ • LinearMap.proj (R := ℚ) (2 : Fin 3)
    let l₁ : Dual ℚ (Fin 3 → ℚ) := LinearMap.proj (R := ℚ) (1 : Fin 3)
    let l₂ : Dual ℚ (Fin 3 → ℚ) := LinearMap.proj (R := ℚ) (2 : Fin 3)
    have hL_inf' : L Rat.infinitePlace.1 = ![l₀, l₁, l₂] := hL_inf
    rw [hL_inf', Fin.prod_univ_three]
    have h0 : Rat.infinitePlace.1 (l₀ x) =
        Real.distInt ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) := by
      change Rat.infinitePlace ((p₀ : ℚ) - α₁ * (u₁ : ℚ) - α₂ * (u₂ : ℚ)) = _
      rw [ratInfinitePlace_apply_real, Real.distInt_def]
      push_cast
      rw [show (p₀ : ℝ) - (α₁ : ℝ) * (u₁ : ℚ) - (α₂ : ℝ) * (u₂ : ℚ) =
        -(((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) - (p₀ : ℝ)) by ring, abs_neg]
    have h1 : Rat.infinitePlace.1 (l₁ x) = |((u₁ : ℚ) : ℝ)| := ratInfinitePlace_apply_real _
    have h2 : Rat.infinitePlace.1 (l₂ x) = |((u₂ : ℚ) : ℝ)| := ratInfinitePlace_apply_real _
    change (Rat.infinitePlace.1 (l₀ x) / Minf * (Rat.infinitePlace.1 (l₁ x) / Minf) *
      (Rat.infinitePlace.1 (l₂ x) / Minf)) * Minf ^ 3 = _
    rw [h0, h1, h2]
    field_simp [hMinf_pos.ne']
  have hfin_cancel :
      (∏ v ∈ Sfin, ∏ i : Fin 3, v.1 (L v.1 i x) / ⨆ j : Fin 3, v (x j)) *
        (∏ v ∈ Sfin, ⨆ j : Fin 3, v (x j)) ^ 3 =
        (∏ v ∈ Sfin, v (p₀ : ℚ)) * (∏ v ∈ Sfin, v (u₁ : ℚ)) * (∏ v ∈ Sfin, v (u₂ : ℚ)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hMv_ne : (⨆ j : Fin 3, v (x j)) ≠ 0 := (hMv_pos v).ne'
    rw [hL_fin v, Fin.prod_univ_three]
    simp only [LinearMap.proj_apply, ← FinitePlace.coe_apply, hx0, hx1, hx2]
    field_simp [hMv_ne]
  rw [approxProd_def, Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one, hHx]
  simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply]
  have hrearr :
      (∏ i : Fin 3, Rat.infinitePlace.1 (L Rat.infinitePlace.1 i x) / Minf) *
        (∏ v ∈ Sfin, ∏ i : Fin 3, v.1 (L v.1 i x) / ⨆ j : Fin 3, v (x j)) *
        (Minf * ∏ v ∈ Sfin, ⨆ j : Fin 3, v (x j)) ^ 3 =
      ((∏ i : Fin 3, Rat.infinitePlace.1 (L Rat.infinitePlace.1 i x) / Minf) * Minf ^ 3) *
        ((∏ v ∈ Sfin, ∏ i : Fin 3, v.1 (L v.1 i x) / ⨆ j : Fin 3, v (x j)) *
          (∏ v ∈ Sfin, ⨆ j : Fin 3, v (x j)) ^ 3) := by ring
  rw [hrearr, hinf_cancel, hfin_cancel]
  have hprod_eq :
      (Real.distInt ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) *
          |((u₁ : ℚ) : ℝ)| * |((u₂ : ℚ) : ℝ)|) *
        ((∏ v ∈ Sfin, v (p₀ : ℚ)) * (∏ v ∈ Sfin, v (u₁ : ℚ)) * (∏ v ∈ Sfin, v (u₂ : ℚ))) =
      Real.distInt ((α₁ : ℝ) * (u₁ : ℚ) + (α₂ : ℝ) * (u₂ : ℚ)) * (∏ v ∈ Sfin, v (p₀ : ℚ)) *
        (|((u₁ : ℚ) : ℝ)| * ∏ v ∈ Sfin, v (u₁ : ℚ)) *
        (|((u₂ : ℚ) : ℝ)| * ∏ v ∈ Sfin, v (u₂ : ℚ)) := by ring
  rw [hprod_eq, abs_mul_prod_finitePlace_eq_one hu₁, abs_mul_prod_finitePlace_eq_one hu₂,
    mul_one, mul_one]
  refine mul_le_of_le_one_right (Real.distInt_nonneg _)
    (Finset.prod_le_one₀ (fun v _ ↦ apply_nonneg v _) fun v _ ↦ ?_)
  exact finitePlace_apply_intCast_le_one v p₀

private lemma abs_num_eq_mulHeight₁_of_one_le_abs {q : ℚ} (hq : 1 ≤ |(q : ℝ)|) :
    |(q.num : ℝ)| = Height.mulHeight₁ q ∧ |(q : ℝ)| * (q.den : ℝ) = Height.mulHeight₁ q := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hnum_eq : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
    have hmul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    rw [← hmul, abs_mul, abs_of_pos hden_pos]
  have hden_le : (q.den : ℝ) ≤ |(q.num : ℝ)| := by
    rw [hnum_eq]; exact le_mul_of_one_le_left hden_pos.le hq
  have hH : Height.mulHeight₁ q = |(q.num : ℝ)| := by
    rw [Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact max_eq_left hden_le
  exact ⟨hH.symm, hnum_eq.symm.trans hH.symm⟩

private lemma mulHeight_round_pair_le {α₁ α₂ q₁ q₂ : ℚ}
    (hq₁ : 1 ≤ |(q₁ : ℝ)|) (hq₂ : 1 ≤ |(q₂ : ℝ)|) :
    let p₀ : ℤ := round ((α₁ : ℝ) * (q₁ : ℝ) + (α₂ : ℝ) * (q₂ : ℝ))
    Height.mulHeight (![(p₀ : ℚ), q₁, q₂] : Fin 3 → ℚ) ≤
      (|(α₁ : ℝ)| + |(α₂ : ℝ)| + 1) * (Height.mulHeight₁ q₁ * Height.mulHeight₁ q₂) := by
  intro p₀
  set x : Fin 3 → ℚ := ![(p₀ : ℚ), q₁, q₂]
  set z : Fin 3 → ℤ := ![p₀ * (q₁.den : ℤ) * (q₂.den : ℤ),
    q₁.num * (q₂.den : ℤ), (q₁.den : ℤ) * q₂.num]
  set c : ℚ := (q₁.den : ℚ) * (q₂.den : ℚ)
  have hc_ne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr q₁.den_nz)
    (Nat.cast_ne_zero.mpr q₂.den_nz)
  have hcx : c • x = ((↑) : ℤ → ℚ) ∘ z := by
    ext i; fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, x, z, c]; push_cast; ring
    · simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, x, z, c]
      push_cast
      calc (q₁.den : ℚ) * (q₂.den : ℚ) * q₁ = (q₁ * q₁.den) * (q₂.den : ℚ) := by ring
        _ = (q₁.num : ℚ) * (q₂.den : ℚ) := by rw [Rat.mul_den_eq_num]
    · simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, x, z, c]
      push_cast
      calc (q₁.den : ℚ) * (q₂.den : ℚ) * q₂ = (q₁.den : ℚ) * (q₂ * q₂.den) := by ring
        _ = (q₁.den : ℚ) * (q₂.num : ℚ) := by rw [Rat.mul_den_eq_num]
  have hq₁_ne : q₁.num ≠ 0 :=
    Rat.num_ne_zero.mpr (Rat.cast_ne_zero.mp (abs_pos.mp (zero_lt_one.trans_le hq₁)))
  have hz_ne : z ≠ 0 := fun h ↦ mul_ne_zero hq₁_ne (Int.natCast_ne_zero.mpr q₂.den_nz)
    (congrFun h 1)
  rw [← Height.mulHeight_smul_eq_mulHeight x hc_ne, hcx]
  set H₁ : ℝ := Height.mulHeight₁ q₁
  set H₂ : ℝ := Height.mulHeight₁ q₂
  have hH₁_pos : 0 < H₁ := Height.mulHeight₁_pos q₁
  have hH₂_pos : 0 < H₂ := Height.mulHeight₁_pos q₂
  obtain ⟨hnum₁, hmul₁⟩ := abs_num_eq_mulHeight₁_of_one_le_abs hq₁
  obtain ⟨hnum₂, hmul₂⟩ := abs_num_eq_mulHeight₁_of_one_le_abs hq₂
  have hden₁ : (q₁.den : ℝ) ≤ H₁ := Rat.den_le_mulHeight₁ q₁
  have hden₂ : (q₂.den : ℝ) ≤ H₂ := Rat.den_le_mulHeight₁ q₂
  have hC₀_ge1 : 1 ≤ |(α₁ : ℝ)| + |(α₂ : ℝ)| + 1 := by
    linarith [abs_nonneg (α₁ : ℝ), abs_nonneg (α₂ : ℝ)]
  have hp₀_abs : |(p₀ : ℝ)| ≤ |(α₁ : ℝ)| * |(q₁ : ℝ)| + |(α₂ : ℝ)| * |(q₂ : ℝ)| + 1 := by
    have hround : |((α₁ : ℝ) * q₁ + (α₂ : ℝ) * q₂) - (p₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have htri := abs_sub_abs_le_abs_sub (p₀ : ℝ) ((α₁ : ℝ) * q₁ + (α₂ : ℝ) * q₂)
    rw [abs_sub_comm] at htri
    have hadd := (abs_add_le ((α₁ : ℝ) * q₁) ((α₂ : ℝ) * q₂)).trans_eq
      (by rw [abs_mul, abs_mul])
    linarith
  have hz0 : |(z 0 : ℝ)| ≤ (|(α₁ : ℝ)| + |(α₂ : ℝ)| + 1) * (H₁ * H₂) := by
    simp only [z, Matrix.cons_val_zero, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    have hd_nn : 0 ≤ (q₁.den : ℝ) * (q₂.den : ℝ) := by positivity
    calc |(p₀ : ℝ)| * (q₁.den : ℝ) * (q₂.den : ℝ)
        = |(p₀ : ℝ)| * ((q₁.den : ℝ) * (q₂.den : ℝ)) := by ring
      _ ≤ (|(α₁ : ℝ)| * |(q₁ : ℝ)| + |(α₂ : ℝ)| * |(q₂ : ℝ)| + 1) *
            ((q₁.den : ℝ) * (q₂.den : ℝ)) := mul_le_mul_of_nonneg_right hp₀_abs hd_nn
      _ = |(α₁ : ℝ)| * (|(q₁ : ℝ)| * q₁.den) * q₂.den +
            |(α₂ : ℝ)| * q₁.den * (|(q₂ : ℝ)| * q₂.den) + q₁.den * q₂.den := by ring
      _ = |(α₁ : ℝ)| * H₁ * q₂.den + |(α₂ : ℝ)| * q₁.den * H₂ + q₁.den * q₂.den := by
            rw [hmul₁, hmul₂]
      _ ≤ |(α₁ : ℝ)| * H₁ * H₂ + |(α₂ : ℝ)| * H₁ * H₂ + H₁ * H₂ := by
            gcongr
      _ = (|(α₁ : ℝ)| + |(α₂ : ℝ)| + 1) * (H₁ * H₂) := by ring
  have hz1 : |(z 1 : ℝ)| ≤ (|(α₁ : ℝ)| + |(α₂ : ℝ)| + 1) * (H₁ * H₂) := by
    change |((q₁.num * (q₂.den : ℤ) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, hnum₁]
    exact (mul_le_mul_of_nonneg_left hden₂ hH₁_pos.le).trans
      (le_mul_of_one_le_left (by positivity) hC₀_ge1)
  have hz2 : |(z 2 : ℝ)| ≤ (|(α₁ : ℝ)| + |(α₂ : ℝ)| + 1) * (H₁ * H₂) := by
    change |(((q₁.den : ℤ) * q₂.num : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, hnum₂]
    exact (mul_le_mul_of_nonneg_right hden₁ hH₂_pos.le).trans
      (le_mul_of_one_le_left (by positivity) hC₀_ge1)
  refine (Rat.mulHeight_le_max_abs hz_ne).trans ?_
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin 3 ↦ |z i|)
  rw [← hi₀, Int.cast_abs]
  fin_cases i₀
  · exact hz0
  · exact hz1
  · exact hz2

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top {W : Submodule ℚ (Fin 3 → ℚ)}
    (hW : W ≠ ⊤) :
    ∃ c : Fin 3 → ℚ, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : Fin 3, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : Fin 3 → ℚ, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero ℚ ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual ℚ (Fin 3 → ℚ) := ψ.comp W.mkQ
  have hdecomp (u : Fin 3 → ℚ) : u = ∑ j : Fin 3, u j • Pi.single j (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma finite_of_le_mul_mulHeight₁_rpow_neg {Γ : Subgroup ℚˣ} {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) :
    {p : Γ × Γ | c ≤ (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
      Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-ε)}.Finite := by
  set B : ℝ := (c⁻¹) ^ ε⁻¹
  have hinj : Function.Injective
      (fun p : Γ × Γ ↦ ((((p.1 : Γ) : ℚˣ) : ℚ), (((p.2 : Γ) : ℚˣ) : ℚ))) :=
    fun p₁ p₂ h ↦ Prod.ext
      (Subtype.ext (Units.ext (Prod.mk.inj h).1))
      (Subtype.ext (Units.ext (Prod.mk.inj h).2))
  have hfinQ : ({q : ℚ | Height.mulHeight₁ q ≤ B} ×ˢ {q : ℚ | Height.mulHeight₁ q ≤ B}).Finite :=
    (Northcott.finite_le B).prod (Northcott.finite_le B)
  refine (hfinQ.preimage hinj.injOn).subset fun p hp ↦ ?_
  set H₁ : ℝ := Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ)
  set H₂ : ℝ := Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)
  have hH₁_ge : 1 ≤ H₁ := Height.one_le_mulHeight₁ _
  have hH₂_ge : 1 ≤ H₂ := Height.one_le_mulHeight₁ _
  have hprod_pos : 0 < H₁ * H₂ := by positivity
  have hp' : c ≤ (H₁ * H₂) ^ (-ε) := hp
  rw [Real.rpow_neg hprod_pos.le] at hp'
  have hrpow_le : (H₁ * H₂) ^ ε ≤ c⁻¹ := by
    calc (H₁ * H₂) ^ ε = (((H₁ * H₂) ^ ε)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ c⁻¹ := inv_anti₀ hc hp'
  have hprod_le : H₁ * H₂ ≤ B := by
    calc H₁ * H₂ = ((H₁ * H₂) ^ ε) ^ ε⁻¹ := by
          rw [← Real.rpow_mul hprod_pos.le, mul_inv_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg hprod_pos.le _) hrpow_le (inv_nonneg.mpr hε.le)
  exact ⟨(le_mul_of_one_le_right (by positivity) hH₂_ge).trans hprod_le,
    (le_mul_of_one_le_left (by positivity) hH₁_ge).trans hprod_le⟩

private lemma finite_sep_of_injOn {α β : Type*} {s : Set α} {t : Set β} {f : α → β}
    (ht : t.Finite) (hf : s.InjOn f) : {x ∈ s | f x ∈ t}.Finite :=
  Set.Finite.of_finite_image (ht.subset (by rintro _ ⟨x, ⟨-, hxt⟩, rfl⟩; exact hxt))
    (hf.mono fun _ hx ↦ hx.1)

private lemma finite_rat_sUnit_near_nonzero_rat (S₀ : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {r : ℚ} (hr : r ≠ 0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    {q : ℚ | (∃ u ∈ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ, (u : ℚ) = q) ∧
      |(q : ℝ) - (r : ℝ)| ≤ |(r : ℝ)| / 2 ∧
      |(q : ℝ) - (r : ℝ)| ≤ C * Height.mulHeight₁ q ^ (-ε)}.Finite := by
  classical
  set S : Finset ℕ := S₀.image fun w ↦ (Rat.HeightOneSpectrum.primesEquiv w : ℕ)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨w, -, rfl⟩
    exact (Rat.HeightOneSpectrum.primesEquiv w).property
  have hr_pos : 0 < |(r : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hr)
  set K₁ : ℝ := max 1 (3 / 2 * |(r : ℝ)|)
  set K₂ : ℝ := max 1 (2 / |(r : ℝ)|)
  set C₁ : ℝ := max 1 (C * (K₁ * K₂))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set B : ℝ := C₁ ^ (ε / 2)⁻¹
  refine ((Northcott.finite_le (h := Height.mulHeight₁ (K := ℚ)) B).union
    ((isAlgebraic_ratCast ℚ r).finite_setOf_abs_sub_mul_prod_padicNorm_le
      hS_prime (half_pos hε))).subset fun q ⟨⟨u, huS, huq⟩, hclose, hrate⟩ ↦ ?_
  by_cases hH : Height.mulHeight₁ q ≤ B
  · exact Or.inl hH
  right; push Not at hH
  subst huq
  set v : ℚ := (u : ℚ)
  set Hv : ℝ := Height.mulHeight₁ v
  have hHv_pos : 0 < Hv := Height.mulHeight₁_pos v
  have hv_lower : |(r : ℝ)| / 2 ≤ |(v : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub (r : ℝ) (v : ℝ)
    rw [abs_sub_comm] at htri; linarith
  have hv_upper : |(v : ℝ)| ≤ 3 / 2 * |(r : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub (v : ℝ) (r : ℝ); linarith
  have hden_pos : (0 : ℝ) < (v.den : ℝ) := Nat.cast_pos.mpr v.den_pos
  have hnum_pos : (0 : ℝ) < |(v.num : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero))
  have hnum_eq : |(v.num : ℝ)| = |(v : ℝ)| * (v.den : ℝ) := by
    have hmul : (v : ℝ) * (v.den : ℝ) = (v.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num v
    rw [← hmul, abs_mul, abs_of_pos hden_pos]
  have hHv_max : Hv = max |(v.num : ℝ)| (v.den : ℝ) := by
    simp only [Hv, Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  have hHv_le_den : Hv ≤ K₁ * (v.den : ℝ) := by
    rw [hHv_max]
    refine max_le ?_ (le_mul_of_one_le_left hden_pos.le (le_max_left _ _))
    rw [hnum_eq]
    exact mul_le_mul_of_nonneg_right (hv_upper.trans (le_max_right _ _)) hden_pos.le
  have hHv_le_num : Hv ≤ K₂ * |(v.num : ℝ)| := by
    rw [hHv_max]
    refine max_le (le_mul_of_one_le_left hnum_pos.le (le_max_left _ _)) ?_
    have h1 : |(r : ℝ)| / 2 * (v.den : ℝ) ≤ |(v.num : ℝ)| := by
      rw [hnum_eq]; exact mul_le_mul_of_nonneg_right hv_lower hden_pos.le
    have h2 : (v.den : ℝ) ≤ 2 / |(r : ℝ)| * |(v.num : ℝ)| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnum_pos.le)
  have hprod_inv :
      (|(v.num : ℝ)| * (v.den : ℝ))⁻¹ ≤ (K₁ * K₂) * Hv ^ (-(2 : ℝ)) := by
    have hsq : Hv ^ 2 ≤ (K₁ * K₂) * (|(v.num : ℝ)| * (v.den : ℝ)) := by
      calc Hv ^ 2 = Hv * Hv := sq Hv
        _ ≤ (K₁ * (v.den : ℝ)) * (K₂ * |(v.num : ℝ)|) :=
            mul_le_mul hHv_le_den hHv_le_num hHv_pos.le (by positivity)
        _ = (K₁ * K₂) * (|(v.num : ℝ)| * (v.den : ℝ)) := by ring
    rw [Real.rpow_neg hHv_pos.le, Real.rpow_two, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = Hv ^ 2 * (Hv ^ 2)⁻¹ := (mul_inv_cancel₀ (pow_ne_zero 2 hHv_pos.ne')).symm
      _ ≤ (K₁ * K₂) * (|(v.num : ℝ)| * (v.den : ℝ)) * (Hv ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = K₁ * K₂ * (Hv ^ 2)⁻¹ * (|(v.num : ℝ)| * (v.den : ℝ)) := by ring
  have hpadic := prod_padicNorm_num_mul_den_of_mem_unit S₀ huS
  have hC₁_le : C₁ ≤ Hv ^ (ε / 2) := by
    rw [← Real.rpow_one C₁, ← inv_mul_cancel₀ (show ε / 2 ≠ 0 by positivity),
      Real.rpow_mul hC₁_pos.le]
    exact Real.rpow_le_rpow (by positivity) hH.le (by positivity)
  change |(v : ℝ) - (r : ℝ)| * (∏ p ∈ S, (padicNorm p v.num : ℝ) * (padicNorm p v.den : ℝ)) ≤
    Hv ^ (-(2 + ε / 2))
  rw [hpadic]
  calc |(v : ℝ) - (r : ℝ)| * (|(v.num : ℝ)| * (v.den : ℝ))⁻¹
      ≤ (C * Hv ^ (-ε)) * ((K₁ * K₂) * Hv ^ (-(2 : ℝ))) :=
          mul_le_mul hrate hprod_inv (by positivity) (by positivity)
    _ = (C * (K₁ * K₂)) * (Hv ^ (-ε) * Hv ^ (-(2 : ℝ))) := by ring
    _ ≤ C₁ * (Hv ^ (-ε) * Hv ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ Hv ^ (ε / 2) * (Hv ^ (-ε) * Hv ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hC₁_le (by positivity)
    _ = Hv ^ (-(2 + ε / 2)) := by
          rw [← Real.rpow_add hHv_pos, ← Real.rpow_add hHv_pos]; ring_nf

private lemma finite_subspace_slice {Γ : Subgroup ℚˣ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hS₀ : Γ ≤ (S₀ : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ)
    {α₁ α₂ : ℚ} {ε : ℝ} (hε : 0 < ε)
    {𝒩 : Set (Γ × Γ)}
    (hge₁ : ∀ p ∈ 𝒩, 1 ≤ |(((p.1 : Γ) : ℚˣ) : ℝ)|)
    (hge₂ : ∀ p ∈ 𝒩, 1 ≤ |(((p.2 : Γ) : ℚˣ) : ℝ)|)
    (hinj : 𝒩.InjOn (fun p : Γ × Γ ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)))
    (hpos : ∀ p ∈ 𝒩,
      0 < Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)))
    (hlt : ∀ p ∈ 𝒩,
      Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) <
        (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
          Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-ε))
    {W : Submodule ℚ (Fin 3 → ℚ)} (hW : W ≠ ⊤) :
    {p ∈ 𝒩 | (![(round ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
        (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) : ℚ),
      (((p.1 : Γ) : ℚˣ) : ℚ), (((p.2 : Γ) : ℚˣ) : ℚ)] : Fin 3 → ℚ) ∈ W}.Finite := by
  obtain ⟨a, ha_ne, haW⟩ := exists_ne_zero_sum_mul_eq_zero_of_ne_top hW
  by_cases ha0 : a 0 = 0
  · refine Set.Subsingleton.finite fun p₁ ⟨hp₁, hx₁⟩ p₂ ⟨hp₂, hx₂⟩ ↦ ?_
    have hrel₁ := haW _ hx₁
    have hrel₂ := haW _ hx₂
    rw [Fin.sum_univ_three, ha0, zero_mul, zero_add] at hrel₁ hrel₂
    change a 1 * (((p₁.1 : Γ) : ℚˣ) : ℚ) + a 2 * (((p₁.2 : Γ) : ℚˣ) : ℚ) = 0 at hrel₁
    change a 1 * (((p₂.1 : Γ) : ℚˣ) : ℚ) + a 2 * (((p₂.2 : Γ) : ℚˣ) : ℚ) = 0 at hrel₂
    by_cases ha1 : a 1 = 0
    · have ha2 : a 2 ≠ 0 := fun ha2 ↦ ha_ne (funext fun j ↦ by fin_cases j <;> assumption)
      rw [ha1, zero_mul, zero_add] at hrel₁
      exact absurd ((mul_eq_zero.mp hrel₁).resolve_left ha2) ((p₁.2 : Γ) : ℚˣ).ne_zero
    · have hdiv (q₁ q₂ : ℚ) (hq₂ : q₂ ≠ 0) (h : a 1 * q₁ + a 2 * q₂ = 0) :
          q₁ / q₂ = -a 2 / a 1 := by
        rw [div_eq_div_iff hq₂ ha1]; linarith
      exact hinj hp₁ hp₂ ((hdiv _ _ ((p₁.2 : Γ) : ℚˣ).ne_zero hrel₁).trans
        (hdiv _ _ ((p₂.2 : Γ) : ℚˣ).ne_zero hrel₂).symm)
  · set β₁ : ℚ := -a 1 / a 0 - α₁
    set β₂ : ℚ := -a 2 / a 0 - α₂
    have hdist_eq : ∀ p ∈ 𝒩,
        (![(round ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
            (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) : ℚ),
          (((p.1 : Γ) : ℚˣ) : ℚ), (((p.2 : Γ) : ℚˣ) : ℚ)] : Fin 3 → ℚ) ∈ W →
        Real.distInt ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
            (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) =
          |(β₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (β₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)| := by
      intro p _ hxW
      set p₀ : ℤ := round ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
        (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ))
      set q₁ : ℚ := (((p.1 : Γ) : ℚˣ) : ℚ)
      set q₂ : ℚ := (((p.2 : Γ) : ℚˣ) : ℚ)
      have hrel := haW _ hxW
      rw [Fin.sum_univ_three] at hrel
      change a 0 * (p₀ : ℚ) + a 1 * q₁ + a 2 * q₂ = 0 at hrel
      have hp₀_eq : (p₀ : ℚ) = (-a 1 / a 0) * q₁ + (-a 2 / a 0) * q₂ := by
        field_simp [ha0]; linarith
      have hsub : (p₀ : ℚ) - (α₁ * q₁ + α₂ * q₂) = β₁ * q₁ + β₂ * q₂ := by
        rw [hp₀_eq]; simp only [β₁, β₂]; ring
      have hsubR : (p₀ : ℝ) - ((α₁ : ℝ) * q₁ + (α₂ : ℝ) * q₂) =
          (β₁ : ℝ) * q₁ + (β₂ : ℝ) * q₂ := by exact_mod_cast hsub
      rw [Real.distInt_def, abs_sub_comm]
      exact congrArg abs hsubR
    by_cases hβ₁ : β₁ = 0
    · by_cases hβ₂ : β₂ = 0
      · refine Set.finite_empty.subset fun p ⟨hp, hxW⟩ ↦ ?_
        exact (hpos p hp).ne' (by simpa [hβ₁, hβ₂] using hdist_eq p hp hxW)
      · have hc_pos : 0 < |(β₂ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hβ₂)
        refine (finite_of_le_mul_mulHeight₁_rpow_neg hε hc_pos).subset fun p ⟨hp, hxW⟩ ↦ ?_
        have hd := hdist_eq p hp hxW
        rw [hβ₁, Rat.cast_zero, zero_mul, zero_add, abs_mul] at hd
        exact ((le_mul_of_one_le_right hc_pos.le (hge₂ p hp)).trans_eq hd.symm).trans
          (hlt p hp).le
    · by_cases hβ₂ : β₂ = 0
      · have hc_pos : 0 < |(β₁ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hβ₁)
        refine (finite_of_le_mul_mulHeight₁_rpow_neg hε hc_pos).subset fun p ⟨hp, hxW⟩ ↦ ?_
        have hd := hdist_eq p hp hxW
        rw [hβ₂, Rat.cast_zero, zero_mul, add_zero, abs_mul] at hd
        exact ((le_mul_of_one_le_right hc_pos.le (hge₁ p hp)).trans_eq hd.symm).trans
          (hlt p hp).le
      · set r : ℚ := -β₂ / β₁
        have hr_ne : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ₂) hβ₁
        have hβ₁_pos : 0 < |(β₁ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hβ₁)
        have hfar := finite_of_le_mul_mulHeight₁_rpow_neg (Γ := Γ) hε
          (show 0 < |(β₁ : ℝ)| * (|(r : ℝ)| / 2) by positivity)
        have hnear := finite_rat_sUnit_near_nonzero_rat S₀ hr_ne
          (inv_pos.mpr hβ₁_pos) hε
        set ratio : Γ × Γ → ℚ := fun p ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)
        refine (hfar.union (finite_sep_of_injOn hnear hinj)).subset fun p ⟨hp, hxW⟩ ↦ ?_
        set q₁ : ℚ := (((p.1 : Γ) : ℚˣ) : ℚ)
        set q₂ : ℚ := (((p.2 : Γ) : ℚˣ) : ℚ)
        have hq₂_ne : (q₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ((p.2 : Γ) : ℚˣ).ne_zero
        have hlin : (β₁ : ℝ) * q₁ + (β₂ : ℝ) * q₂ =
            (β₁ : ℝ) * q₂ * ((ratio p : ℝ) - (r : ℝ)) := by
          simp only [ratio, r, q₁, q₂, Rat.cast_div, Rat.cast_neg]
          have hβ₁R : (β₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hβ₁
          field_simp [hq₂_ne, hβ₁R]; ring
        have hprod_bound :
            |(β₁ : ℝ)| * |(ratio p : ℝ) - (r : ℝ)| ≤
              (Height.mulHeight₁ q₁ * Height.mulHeight₁ q₂) ^ (-ε) := by
          calc |(β₁ : ℝ)| * |(ratio p : ℝ) - (r : ℝ)|
              ≤ |(β₁ : ℝ)| * |(q₂ : ℝ)| * |(ratio p : ℝ) - (r : ℝ)| := by
                have h1 := mul_le_mul_of_nonneg_left (hge₂ p hp) hβ₁_pos.le
                rw [mul_one] at h1
                exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |(β₁ : ℝ) * q₁ + (β₂ : ℝ) * q₂| := by rw [hlin, abs_mul, abs_mul]
            _ = Real.distInt ((α₁ : ℝ) * q₁ + (α₂ : ℝ) * q₂) := (hdist_eq p hp hxW).symm
            _ ≤ (Height.mulHeight₁ q₁ * Height.mulHeight₁ q₂) ^ (-ε) := (hlt p hp).le
        by_cases hdist_r : |(ratio p : ℝ) - (r : ℝ)| ≤ |(r : ℝ)| / 2
        · right
          refine ⟨hp, ⟨((p.1 : Γ) : ℚˣ) * ((p.2 : Γ) : ℚˣ)⁻¹,
            hS₀ (Γ.mul_mem p.1.2 (Γ.inv_mem p.2.2)), by simp [ratio, div_eq_mul_inv]⟩,
            hdist_r, ?_⟩
          have hH_div : Height.mulHeight₁ (ratio p) ≤
              Height.mulHeight₁ q₁ * Height.mulHeight₁ q₂ := by
            simpa [ratio, q₁, q₂, div_eq_mul_inv, Height.mulHeight₁_inv] using
              Height.mulHeight₁_mul_le q₁ q₂⁻¹
          have hrpow_div :
              (Height.mulHeight₁ q₁ * Height.mulHeight₁ q₂) ^ (-ε) ≤
                Height.mulHeight₁ (ratio p) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (Height.mulHeight₁_pos _) hH_div (by linarith)
          rw [inv_mul_eq_div, le_div_iff₀' hβ₁_pos]
          exact hprod_bound.trans hrpow_div
        · left
          push Not at hdist_r
          exact (mul_le_mul_of_nonneg_left hdist_r.le hβ₁_pos.le).trans hprod_bound

private lemma three_pow_div_two_not_int (n : ℕ) : ¬ ∃ z : ℤ, (3 : ℚ) ^ n / 2 = (z : ℚ) := by
  rintro ⟨z, hz⟩
  have hQ : (3 : ℚ) ^ n = 2 * (z : ℚ) := by linarith
  have hZ : (3 : ℤ) ^ n = 2 * z := by exact_mod_cast hQ
  have heven : Even ((3 : ℤ) ^ n) := ⟨z, by linarith⟩
  have hodd : Odd ((3 : ℤ) ^ n) := Odd.pow ⟨1, by ring⟩
  exact Int.not_even_iff_odd.mpr hodd heven

end Helpers

namespace PaperLib.Rat

/-- Let $\Gamma \le \mathbb{Q}^\times$ be a finitely generated multiplicative subgroup, let
$\alpha_1, \alpha_2 \in \mathbb{Q}^\times$ be nonzero rationals, and let $\varepsilon > 0$. Any set
$\mathcal{N} \subseteq \Gamma \times \Gamma$ of pairs $(u_1, u_2)$ with $|u_1| \ge 1$,
$|u_2| \ge 1$, pairwise distinct ratios $u_1 / u_2$, and
$$0 < \|\alpha_1 u_1 + \alpha_2 u_2\| < (H(u_1) H(u_2))^{-\varepsilon}$$
is finite. -/
theorem finite_sUnit_pairs_distInt_lt {Γ : Subgroup ℚˣ} (hΓ : Γ.FG)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {𝒩 : Set (Γ × Γ)}
    (hge₁ : ∀ p ∈ 𝒩, 1 ≤ |(((p.1 : Γ) : ℚˣ) : ℝ)|)
    (hge₂ : ∀ p ∈ 𝒩, 1 ≤ |(((p.2 : Γ) : ℚˣ) : ℝ)|)
    (hinj : 𝒩.InjOn (fun p : Γ × Γ ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)))
    (hpos : ∀ p ∈ 𝒩,
      0 < Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)))
    (hlt : ∀ p ∈ 𝒩,
      Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) <
        (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
          Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-ε)) :
    𝒩.Finite := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_le_sUnit_of_fg hΓ
  set Sfin : Finset (FinitePlace ℚ) := S₀.image FinitePlace.mk
  set LInf : Fin 3 → Dual ℚ (Fin 3 → ℚ) :=
    ![LinearMap.proj (R := ℚ) (0 : Fin 3) - α₁ • LinearMap.proj (R := ℚ) (1 : Fin 3) -
        α₂ • LinearMap.proj (R := ℚ) (2 : Fin 3),
      LinearMap.proj (R := ℚ) (1 : Fin 3),
      LinearMap.proj (R := ℚ) (2 : Fin 3)]
  let L : AbsoluteValue ℚ ℝ → Fin 3 → Dual ℚ (Fin 3 → ℚ) := fun v ↦
    if v = _root_.Rat.infinitePlace.1 then LInf
    else fun i ↦ LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) i
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := ℚ) (ι := Fin 3) (by decide) {_root_.Rat.infinitePlace} Sfin id
    (fun _ _ ↦ ⟨rfl⟩) (fun _ _ ↦ ⟨rfl⟩) L
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]; simpa [L, LInf] using
        linearIndependent_sub_two_proj_fin_three α₁ α₂)
    (fun v _ ↦ by
      simp only [L, finitePlace_val_ne_infinitePlace v, ↓reduceIte]
      exact linearIndependent_proj_fin_three)
    (half_pos hε)
  set C₀ : ℝ := |(α₁ : ℝ)| + |(α₂ : ℝ)| + 1
  have hα₁_pos : 0 < |(α₁ : ℝ)| := abs_pos.mpr (_root_.Rat.cast_ne_zero.mpr hα₁)
  have hα₂_pos : 0 < |(α₂ : ℝ)| := abs_pos.mpr (_root_.Rat.cast_ne_zero.mpr hα₂)
  have hC₀_ge : 1 ≤ C₀ := by linarith
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge
  set ratio : Γ × Γ → ℚ := fun p ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)
  set pt : Γ × Γ → Fin 3 → ℚ := fun p ↦
    ![(round ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
        (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) : ℚ),
      (((p.1 : Γ) : ℚˣ) : ℚ), (((p.2 : Γ) : ℚˣ) : ℚ)]
  have hsmall_fin : {p ∈ 𝒩 | Height.mulHeight₁ (ratio p) ≤ C₀ ^ 2}.Finite :=
    finite_sep_of_injOn (Northcott.finite_le (C₀ ^ 2)) hinj
  have hsub_fin : (⋃ W ∈ T, {p ∈ 𝒩 | pt p ∈ W}).Finite :=
    T.finite_toSet.biUnion fun W hWT ↦
      finite_subspace_slice hS₀ hε hge₁ hge₂ hinj hpos hlt (hT_prop W hWT)
  refine (hsmall_fin.union hsub_fin).subset fun p hp ↦ ?_
  by_cases hH_le : Height.mulHeight₁ (ratio p) ≤ C₀ ^ 2
  · exact Or.inl ⟨hp, hH_le⟩
  right; push Not at hH_le
  set M : ℝ := Height.mulHeight (pt p)
  have hM_pos : 0 < M := Height.mulHeight_pos (pt p)
  have hdiv_le_M : Height.mulHeight₁ (ratio p) ≤ M :=
    Height.mulHeight₁_div_le_mulHeight (pt p) 1 2
  have hC₀_lt_M : C₀ ^ 2 < M := hH_le.trans_le hdiv_le_M
  set Hprod : ℝ := Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
    Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)
  have hHprod_pos : 0 < Hprod := by positivity
  have hM_upper : M ≤ C₀ * Hprod := mulHeight_round_pair_le (hge₁ p hp) (hge₂ p hp)
  have hrpow_Hprod : Hprod ^ (-ε) ≤ C₀ ^ ε * M ^ (-ε) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hM_pos hM_upper (by linarith : -ε ≤ 0)
    rw [Real.mul_rpow hC₀_pos.le hHprod_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC₀_pos.le ε)
    rwa [← mul_assoc, ← Real.rpow_add hC₀_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h2
  have hC₀_eps : C₀ ^ ε ≤ M ^ (ε / 2) := by
    calc C₀ ^ ε = (C₀ ^ (2 : ℝ)) ^ (ε / 2) := by
          rw [← Real.rpow_mul hC₀_pos.le]; ring_nf
      _ ≤ M ^ (ε / 2) := by
          rw [Real.rpow_two]
          exact Real.rpow_le_rpow (by positivity) hC₀_lt_M.le (by positivity)
  have happrox_cube :
      approxProd {_root_.Rat.infinitePlace} Sfin id L (pt p) * M ^ 3 ≤ M ^ (-ε / 2) := by
    calc approxProd {_root_.Rat.infinitePlace} Sfin id L (pt p) * M ^ 3
        ≤ Real.distInt ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) +
            (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) :=
          approxProd_mul_mulHeight_cube_le_distInt (by simp [L, LInf])
            (fun v ↦ by simp [L, finitePlace_val_ne_infinitePlace v]) (hS₀ p.1.2) (hS₀ p.2.2)
      _ ≤ Hprod ^ (-ε) := (hlt p hp).le
      _ ≤ C₀ ^ ε * M ^ (-ε) := hrpow_Hprod
      _ ≤ M ^ (ε / 2) * M ^ (-ε) :=
          mul_le_mul_of_nonneg_right hC₀_eps (Real.rpow_nonneg hM_pos.le _)
      _ = M ^ (-ε / 2) := by rw [← Real.rpow_add hM_pos]; ring_nf
  have hpt_ne : pt p ≠ 0 := fun h ↦ ((p.1 : Γ) : ℚˣ).ne_zero (congrFun h 1)
  obtain ⟨W, hWT, hxW⟩ := hT_cov (pt p) hpt_ne <| by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    change _ ≤ M ^ (-(3 : ℝ) - ε / 2)
    rw [← le_div_iff₀ (pow_pos hM_pos 3)] at happrox_cube
    refine happrox_cube.trans_eq ?_
    rw [div_eq_mul_inv, show M ^ 3 = M ^ (3 : ℝ) by norm_num, ← Real.rpow_neg hM_pos.le,
      ← Real.rpow_add hM_pos]
    ring_nf
  exact Set.mem_biUnion hWT ⟨hp, hxW⟩

/-- Integrality corollary for infinite families of rational $S$-unit pairs near integers: if an
infinite set $\mathcal{N} \subseteq \Gamma \times \Gamma$ over a finitely generated subgroup
$\Gamma \le \mathbb{Q}^\times$ has $|u_1| \ge 1$, $|u_2| \ge 1$, pairwise distinct ratios
$u_1 / u_2$, and $\|\alpha_1 u_1 + \alpha_2 u_2\| < (H(u_1) H(u_2))^{-\varepsilon}$ for
nonzero $\alpha_1, \alpha_2 \in \mathbb{Q}$ and $\varepsilon > 0$, then infinitely many pairs
$(u_1, u_2) \in \mathcal{N}$ satisfy $\alpha_1 u_1 + \alpha_2 u_2 \in \mathbb{Z}$. -/
theorem infinite_sUnit_pairs_sum_int_of_infinite {Γ : Subgroup ℚˣ} (hΓ : Γ.FG)
    {α₁ α₂ : ℚ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {𝒩 : Set (Γ × Γ)} (hinf : 𝒩.Infinite)
    (hge₁ : ∀ p ∈ 𝒩, 1 ≤ |(((p.1 : Γ) : ℚˣ) : ℝ)|)
    (hge₂ : ∀ p ∈ 𝒩, 1 ≤ |(((p.2 : Γ) : ℚˣ) : ℝ)|)
    (hinj : 𝒩.InjOn (fun p : Γ × Γ ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)))
    (hlt : ∀ p ∈ 𝒩,
      Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ)) <
        (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
          Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-ε)) :
    {p ∈ 𝒩 | ∃ m : ℤ,
      (α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ) = m}.Infinite := by
  have hfin :
      {p ∈ 𝒩 | 0 < Real.distInt
        ((α₁ : ℝ) * (((p.1 : Γ) : ℚˣ) : ℝ) + (α₂ : ℝ) * (((p.2 : Γ) : ℚˣ) : ℝ))}.Finite :=
    finite_sUnit_pairs_distInt_lt hΓ hα₁ hα₂ hε
      (fun p hp ↦ hge₁ p hp.1) (fun p hp ↦ hge₂ p hp.1) (hinj.mono fun _ hp ↦ hp.1)
      (fun _ hp ↦ hp.2) (fun p hp ↦ hlt p hp.1)
  refine Set.Infinite.mono ?_ (hinf.sdiff hfin)
  rintro p ⟨hp₁, hp₂⟩
  exact ⟨hp₁, Real.distInt_eq_zero_iff.mp
    (le_antisymm (not_lt.mp fun hpos ↦ hp₂ ⟨hp₁, hpos⟩) (Real.distInt_nonneg _))⟩

/-- Sharpness of the positivity hypothesis $0 < \|\alpha_1 u_1 + \alpha_2 u_2\|$: in
$\Gamma = \langle 2, 3 \rangle \le \mathbb{Q}^\times$, for every $\varepsilon > 0$, the family
$(3^m / 2, 3^{2m} / 2)$ ($m \ge 1$) is infinite, satisfies $|u_i| \ge 1$, $u_1 \ne -u_2$, pairwise
distinct ratios $u_1 / u_2$ and $u_2 / u_1$, and
$\|u_1 + u_2\| = 0 < (H(u_1) H(u_2))^{-\varepsilon}$, yet no member has either coordinate in
$\mathbb{Z}$. -/
theorem infinite_twoThree_pairs_distInt_zero_not_int {ε : ℝ} (hε : 0 < ε) :
    let Γ : Subgroup ℚˣ :=
      Subgroup.closure ({Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)} : Set ℚˣ)
    ∃ 𝒩 : Set (Γ × Γ),
      𝒩.Infinite ∧
      (∀ p ∈ 𝒩, 1 ≤ |(((p.1 : Γ) : ℚˣ) : ℝ)|) ∧
      (∀ p ∈ 𝒩, 1 ≤ |(((p.2 : Γ) : ℚˣ) : ℝ)|) ∧
      (∀ p ∈ 𝒩, (((p.1 : Γ) : ℚˣ) : ℚ) ≠ -(((p.2 : Γ) : ℚˣ) : ℚ)) ∧
      𝒩.InjOn (fun p : Γ × Γ ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)) ∧
      𝒩.InjOn (fun p : Γ × Γ ↦ (((p.2 : Γ) : ℚˣ) : ℚ) / (((p.1 : Γ) : ℚˣ) : ℚ)) ∧
      (∀ p ∈ 𝒩,
        Real.distInt ((((p.1 : Γ) : ℚˣ) : ℝ) + (((p.2 : Γ) : ℚˣ) : ℝ)) = 0 ∧
        Real.distInt ((((p.1 : Γ) : ℚˣ) : ℝ) + (((p.2 : Γ) : ℚˣ) : ℝ)) <
          (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
            Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-ε)) ∧
      ∀ p ∈ 𝒩, (¬ ∃ m₁ : ℤ, (((p.1 : Γ) : ℚˣ) : ℚ) = m₁) ∧
        (¬ ∃ m₂ : ℤ, (((p.2 : Γ) : ℚˣ) : ℚ) = m₂) := by
  intro Γ
  let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
  let u₃ : ℚˣ := Units.mk0 3 (by norm_num)
  have hu₂ : u₂ ∈ Γ := Subgroup.subset_closure (by simp [u₂])
  have hu₃ : u₃ ∈ Γ := Subgroup.subset_closure (by simp [u₃])
  let g₁ : ℕ → Γ := fun k ↦ ⟨u₃ ^ (k + 1) * u₂⁻¹, Γ.mul_mem (Γ.pow_mem hu₃ _) (Γ.inv_mem hu₂)⟩
  let g₂ : ℕ → Γ := fun k ↦
    ⟨u₃ ^ (2 * (k + 1)) * u₂⁻¹, Γ.mul_mem (Γ.pow_mem hu₃ _) (Γ.inv_mem hu₂)⟩
  let f : ℕ → Γ × Γ := fun k ↦ (g₁ k, g₂ k)
  have hg₁_val (k : ℕ) : (((g₁ k : Γ) : ℚˣ) : ℚ) = (3 : ℚ) ^ (k + 1) / 2 := by
    simp [g₁, u₂, u₃, div_eq_mul_inv]
  have hg₂_val (k : ℕ) : (((g₂ k : Γ) : ℚˣ) : ℚ) = (3 : ℚ) ^ (2 * (k + 1)) / 2 := by
    simp [g₂, u₂, u₃, div_eq_mul_inv]
  have hrat₂₁ (k : ℕ) :
      ((((f k).2 : Γ) : ℚˣ) : ℚ) / ((((f k).1 : Γ) : ℚˣ) : ℚ) = (3 : ℚ) ^ (k + 1) := by
    simp only [f, hg₁_val, hg₂_val]
    have h3 : (3 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    field_simp [h3]
  have hrat₁₂ (k : ℕ) :
      ((((f k).1 : Γ) : ℚˣ) : ℚ) / ((((f k).2 : Γ) : ℚˣ) : ℚ) = ((3 : ℚ) ^ (k + 1))⁻¹ := by
    rw [← inv_div, hrat₂₁]
  have hpow_inj : Function.Injective (fun k : ℕ ↦ (3 : ℚ) ^ (k + 1)) := fun k₁ k₂ h ↦
    Nat.succ.inj (pow_right_injective₀ (by norm_num) (by norm_num) h)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    hpow_inj (by dsimp only; rw [← hrat₂₁ k₁, ← hrat₂₁ k₂, h])
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₁_val, _root_.Rat.cast_div, _root_.Rat.cast_pow, _root_.Rat.cast_ofNat]
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
    rw [abs_of_pos (by positivity)]; linarith
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₂_val, _root_.Rat.cast_div, _root_.Rat.cast_pow, _root_.Rat.cast_ofNat]
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (2 * (k + 1)) := le_self_pow₀ (by norm_num) (by omega)
    rw [abs_of_pos (by positivity)]; linarith
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₁_val, hg₂_val]
    have h1 : (0 : ℚ) < (3 : ℚ) ^ (k + 1) / 2 := by positivity
    have h2 : (0 : ℚ) < (3 : ℚ) ^ (2 * (k + 1)) / 2 := by positivity
    linarith
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ h
    dsimp only at h
    rw [hrat₁₂, hrat₁₂, inv_inj] at h
    exact congrArg f (hpow_inj h)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ h
    dsimp only at h
    rw [hrat₂₁, hrat₂₁] at h
    exact congrArg f (hpow_inj h)
  · rintro _ ⟨k, rfl⟩
    have hodd₁ : Odd ((3 : ℤ) ^ (k + 1)) := Odd.pow ⟨1, by ring⟩
    have hodd₂ : Odd ((3 : ℤ) ^ (2 * (k + 1))) := Odd.pow ⟨1, by ring⟩
    obtain ⟨z, hz⟩ := hodd₁.add_odd hodd₂
    have hsum_int :
        ((((f k).1 : Γ) : ℚˣ) : ℝ) + ((((f k).2 : Γ) : ℚˣ) : ℝ) = (z : ℝ) := by
      simp only [f, hg₁_val, hg₂_val, _root_.Rat.cast_div, _root_.Rat.cast_pow,
        _root_.Rat.cast_ofNat]
      have hzR : (3 : ℝ) ^ (k + 1) + (3 : ℝ) ^ (2 * (k + 1)) = (z : ℝ) + (z : ℝ) := by
        exact_mod_cast hz
      linarith
    have hd0 : Real.distInt (((((f k).1 : Γ) : ℚˣ) : ℝ) + ((((f k).2 : Γ) : ℚˣ) : ℝ)) = 0 := by
      rw [hsum_int, Real.distInt_intCast]
    have hH_ge : 1 ≤ Height.mulHeight₁ ((((f k).1 : Γ) : ℚˣ) : ℚ) *
        Height.mulHeight₁ ((((f k).2 : Γ) : ℚˣ) : ℚ) :=
      one_le_mul_of_one_le_of_one_le (Height.one_le_mulHeight₁ _) (Height.one_le_mulHeight₁ _)
    have hrpow_pos : 0 < (Height.mulHeight₁ ((((f k).1 : Γ) : ℚˣ) : ℚ) *
        Height.mulHeight₁ ((((f k).2 : Γ) : ℚˣ) : ℚ)) ^ (-ε) := by
      rw [Real.rpow_neg (zero_le_one.trans hH_ge)]
      exact inv_pos.mpr (zero_lt_one.trans_le (Real.one_le_rpow hH_ge hε.le))
    exact ⟨hd0, hd0.trans_lt hrpow_pos⟩
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₁_val, hg₂_val]
    exact ⟨three_pow_div_two_not_int (k + 1), three_pow_div_two_not_int (2 * (k + 1))⟩

/-- Sharpness of the archimedean lower bounds $|u_i| \ge 1$: in
$\Gamma = \langle 2, 3 \rangle \le \mathbb{Q}^\times$, the family $(3, 2^{-m})$ ($m \ge 4$) is
infinite, satisfies $|u_1| \ge 1$, $|u_2| < 1$, pairwise distinct ratios $u_1 / u_2$, and
$0 < \|u_1 + u_2\| < (H(u_1) H(u_2))^{-1/2}$. -/
theorem infinite_twoThree_pairs_lt_one_distInt_pos :
    let Γ : Subgroup ℚˣ :=
      Subgroup.closure ({Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)} : Set ℚˣ)
    ∃ 𝒩 : Set (Γ × Γ),
      𝒩.Infinite ∧
      (∀ p ∈ 𝒩, 1 ≤ |(((p.1 : Γ) : ℚˣ) : ℝ)|) ∧
      (∀ p ∈ 𝒩, |(((p.2 : Γ) : ℚˣ) : ℝ)| < 1) ∧
      𝒩.InjOn (fun p : Γ × Γ ↦ (((p.1 : Γ) : ℚˣ) : ℚ) / (((p.2 : Γ) : ℚˣ) : ℚ)) ∧
      (∀ p ∈ 𝒩,
        0 < Real.distInt ((((p.1 : Γ) : ℚˣ) : ℝ) + (((p.2 : Γ) : ℚˣ) : ℝ))) ∧
      ∀ p ∈ 𝒩,
        Real.distInt ((((p.1 : Γ) : ℚˣ) : ℝ) + (((p.2 : Γ) : ℚˣ) : ℝ)) <
          (Height.mulHeight₁ (((p.1 : Γ) : ℚˣ) : ℚ) *
            Height.mulHeight₁ (((p.2 : Γ) : ℚˣ) : ℚ)) ^ (-(1 / 2 : ℝ)) := by
  intro Γ
  let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
  let u₃ : ℚˣ := Units.mk0 3 (by norm_num)
  have hu₂ : u₂ ∈ Γ := Subgroup.subset_closure (by simp [u₂])
  have hu₃ : u₃ ∈ Γ := Subgroup.subset_closure (by simp [u₃])
  let g₁ : Γ := ⟨u₃, hu₃⟩
  let g₂ : ℕ → Γ := fun k ↦ ⟨(u₂ ^ (k + 4))⁻¹, Γ.inv_mem (Γ.pow_mem hu₂ _)⟩
  let f : ℕ → Γ × Γ := fun k ↦ (g₁, g₂ k)
  have hg₁_val : (((g₁ : Γ) : ℚˣ) : ℚ) = 3 := rfl
  have hg₂_val (k : ℕ) : (((g₂ k : Γ) : ℚˣ) : ℚ) = ((2 : ℚ) ^ (k + 4))⁻¹ := by
    simp [g₂, u₂]
  have hrat (k : ℕ) :
      ((((f k).1 : Γ) : ℚˣ) : ℚ) / ((((f k).2 : Γ) : ℚˣ) : ℚ) = 3 * (2 : ℚ) ^ (k + 4) := by
    simp [f, hg₁_val, hg₂_val, div_inv_eq_mul]
  have hrat_inj : Function.Injective (fun k : ℕ ↦ 3 * (2 : ℚ) ^ (k + 4)) := fun k₁ k₂ h ↦ by
    have hpow : (2 : ℚ) ^ (k₁ + 4) = (2 : ℚ) ^ (k₂ + 4) :=
      mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h
    have heq := pow_right_injective₀ (by norm_num) (by norm_num) hpow
    omega
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    hrat_inj (by dsimp only; rw [← hrat k₁, ← hrat k₂, h])
  have hdist_val (k : ℕ) :
      Real.distInt (((((f k).1 : Γ) : ℚˣ) : ℝ) + ((((f k).2 : Γ) : ℚˣ) : ℝ)) =
        ((2 : ℝ) ^ (k + 4))⁻¹ := by
    simp only [f, hg₁_val, hg₂_val, _root_.Rat.cast_ofNat, _root_.Rat.cast_inv,
      _root_.Rat.cast_pow]
    rw [show (3 : ℝ) + ((2 : ℝ) ^ (k + 4))⁻¹ = ((2 : ℝ) ^ (k + 4))⁻¹ + ((3 : ℤ) : ℝ) by
      push_cast; ring, Real.distInt_add_intCast, Real.distInt_def]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 < ((2 : ℝ) ^ (k + 4))⁻¹ := by positivity
    have hle : ((2 : ℝ) ^ (k + 4))⁻¹ ≤ 1 / 16 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h16
    have hround : round (((2 : ℝ) ^ (k + 4))⁻¹) = 0 :=
      round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hround, Int.cast_zero, sub_zero, abs_of_pos hpos]
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₁_val, _root_.Rat.cast_ofNat]; norm_num
  · rintro _ ⟨k, rfl⟩
    simp only [f, hg₂_val, _root_.Rat.cast_inv, _root_.Rat.cast_pow, _root_.Rat.cast_ofNat]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ h
    dsimp only at h
    rw [hrat, hrat] at h
    exact congrArg f (hrat_inj h)
  · rintro _ ⟨k, rfl⟩
    rw [hdist_val]
    positivity
  · rintro _ ⟨k, rfl⟩
    rw [hdist_val]
    simp only [f, hg₁_val, hg₂_val]
    have hH₃ : Height.mulHeight₁ (3 : ℚ) = 3 := by
      exact_mod_cast _root_.Rat.mulHeight₁_natCast 3
    have hH₂ : Height.mulHeight₁ (((2 : ℚ) ^ (k + 4))⁻¹) = (2 : ℝ) ^ (k + 4) := by
      rw [Height.mulHeight₁_inv, Height.mulHeight₁_pow]
      have h2 : Height.mulHeight₁ (2 : ℚ) = 2 := by
        exact_mod_cast _root_.Rat.mulHeight₁_natCast 2
      rw [h2]
    rw [hH₃, hH₂]
    set P : ℝ := (2 : ℝ) ^ (k + 4)
    have hP_ge : (16 : ℝ) ≤ P := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ P := pow_le_pow_right₀ (by norm_num) (by omega)
    have hP_pos : 0 < P := by linarith
    have hinv_eq : P⁻¹ = (P ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_mul hP_pos.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [hinv_eq]
    refine Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by norm_num)
    rw [Real.rpow_two]
    nlinarith

end PaperLib.Rat
