module

public import PaperLib.FieldTheory.IsAlgClosed.QuasiAlgClosed
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Tsen–Lang Transcendence Permanence and Strict Separation of Lang's $C_r$ Hierarchy

Building on `Field.IsCr`, `Field.IsStrongCr`, Lang–Nagata's multi-form theorem, and algebraic
permanence from `PaperLib.FieldTheory.IsAlgClosed.QuasiAlgClosed`, this module proves under
standard Lean axioms:

1. **Tsen–Lang rational function field step**: both `Field.IsStrongCr r K → Field.IsStrongCr (r + 1)
   (RatFunc K)` and `Field.IsCr r K → Field.IsCr (r + 1) (RatFunc K)`.
2. **Transcendence-degree permanence**: if `Algebra.trdeg K L ≤ s`, then `Field.IsStrongCr r₀ K`
   implies `Field.IsStrongCr (r₀ + s) L` and `Field.IsCr r₀ K` implies `Field.IsCr (r₀ + s) L`,
   with corollaries over algebraically closed fields (`r` and `s`) and over finite fields (`s + 1`).
3. **Characteristic-free strict separation at every level**: for every base field `k`, `r : ℕ`, and
   every positive degree `d > 0`, the iterated rational function field
   `PaperLib.Field.IteratedRatFunc r k` admits an anisotropic homogeneous form of degree `d` in
   `d ^ r` variables, showing that `PaperLib.Field.IteratedRatFunc (r + 1) k` is strongly
   $C_{r + 1}$ (when `IsAlgClosed k`) yet not $C_r$, witnessed in characteristic `0` over `ℂ` and
   characteristic `2` over `AlgebraicClosure (ZMod 2)`.

## Main definitions

* `PaperLib.Field.IteratedRatFunc.bundled`, `PaperLib.Field.IteratedRatFunc`,
  `PaperLib.Field.instFieldIteratedRatFunc`: `r`-fold iterated univariate rational function field
  over `k` together with its recursive `Field` structure.
* `PaperLib.Field.IteratedRatFunc.zeroRingEquiv`, `PaperLib.Field.IteratedRatFunc.succRingEquiv`:
  canonical ring equivalences identifying level `0` with `k` and level `r + 1` with `RatFunc`
  of level `r`.

## Main results

* `PaperLib.Field.IsStrongCr.ratFunc_succ`, `PaperLib.Field.instIsStrongCrRatFuncSucc`,
  `PaperLib.Field.IsCr.ratFunc_succ`, `PaperLib.Field.instIsCrRatFuncSucc`.
* `PaperLib.Field.IsStrongCr.add_of_trdeg_le`, `PaperLib.Field.IsStrongCr.of_trdeg_le`,
  `PaperLib.Field.IsStrongCr.of_finite_of_trdeg_le`, `PaperLib.Field.IsCr.add_of_trdeg_le`,
  `PaperLib.Field.IsCr.of_trdeg_le`, `PaperLib.Field.IsCr.of_finite_of_trdeg_le`.
* `PaperLib.Field.IteratedRatFunc.zero_eq`, `PaperLib.Field.IteratedRatFunc.succ_eq`,
  `PaperLib.Field.IteratedRatFunc.zeroRingEquiv_apply`,
  `PaperLib.Field.IteratedRatFunc.zeroRingEquiv_symm_apply`,
  `PaperLib.Field.IteratedRatFunc.succRingEquiv_apply`,
  `PaperLib.Field.IteratedRatFunc.succRingEquiv_symm_apply`,
  `PaperLib.Field.IteratedRatFunc.ringChar_eq`.
* `PaperLib.Field.IsStrongCr.iteratedRatFunc`, `PaperLib.Field.instIsStrongCrIteratedRatFunc`.
* `PaperLib.Field.IteratedRatFunc.exists_isHomogeneous_eval_eq_zero_iff`,
  `PaperLib.Field.IteratedRatFunc.exists_isHomogeneous_forall_eval_ne_zero`,
  `PaperLib.Field.not_isCr_iteratedRatFunc_succ`,
  `PaperLib.Field.isStrongCr_succ_and_not_isCr_iteratedRatFunc`,
  `PaperLib.Field.isStrongCr_succ_and_not_isCr_iteratedRatFunc_complex`,
  `PaperLib.Field.isStrongCr_succ_and_not_isCr_iteratedRatFunc_algClosure_zmod_two`,
  `PaperLib.Field.exists_isStrongCr_succ_and_not_isCr`, `PaperLib.RatFunc.not_isC1_ratFunc`.

## References

* C. C. Tsen, *Zur Stufentheorie der Quasi-algebraisch-Abgeschlossenheit kommutativer Körper*,
  J. Chinese Math. Soc. **1** (1936), 81–92.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

tsen-lang, quasi-algebraically closed, C_r field, rational function field, transcendence degree
-/

universe u v

public section

open scoped IntermediateField Cardinal

namespace PaperLib

namespace Field

/-! ### Rational function field permanence for strong $C_r$ and $C_r$ -/

section RatFuncHelpers

private lemma prod_pow_proj_isHomogeneous {S R σ α ι : Type*} [CommSemiring S] [CommSemiring R]
    (π : α → S → MvPolynomial σ R) (hone : ∀ a, (π a 1).IsHomogeneous 0)
    (hmul : ∀ {z₁ z₂ d₁ d₂}, (∀ a, (π a z₁).IsHomogeneous d₁) →
      (∀ a, (π a z₂).IsHomogeneous d₂) → ∀ a, (π a (z₁ * z₂)).IsHomogeneous (d₁ + d₂))
    (z : ι → S) (hz : ∀ i a, (π a (z i)).IsHomogeneous 1) (s : Finset ι) (m : ι → ℕ) :
    ∀ a, (π a (∏ i ∈ s, z i ^ m i)).IsHomogeneous (∑ i ∈ s, m i) := by
  classical
  have hpow (i : ι) (k : ℕ) : ∀ a, (π a (z i ^ k)).IsHomogeneous k := by
    induction k with
    | zero => simpa using hone
    | succ k ih => exact fun a ↦ pow_succ (z i) k ▸ hmul ih (hz i) a
  induction s using Finset.induction_on with
  | empty => simpa using hone
  | @insert i s his ih =>
    intro a; rw [Finset.prod_insert his, Finset.sum_insert his]
    exact hmul (hpow i (m i)) ih a

private lemma poly_coeff_mul_isHomogeneous {R σ : Type*} [CommSemiring R]
    {P₁ P₂ : Polynomial (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    (h₁ : ∀ w, (P₁.coeff w).IsHomogeneous d₁) (h₂ : ∀ w, (P₂.coeff w).IsHomogeneous d₂) (w : ℕ) :
    ((P₁ * P₂).coeff w).IsHomogeneous (d₁ + d₂) := by
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ ↦ (h₁ ij.1).mul (h₂ ij.2)

private lemma clear_denom_finset {K ι : Type*} [_root_.Field K] [DecidableEq ι] (s : Finset ι)
    (c : ι → RatFunc K) :
    (∏ t ∈ s, (c t).denom) ≠ 0 ∧ ∀ t ∈ s,
      algebraMap (Polynomial K) (RatFunc K) ((c t).num * ∏ t' ∈ s.erase t, (c t').denom) =
        algebraMap (Polynomial K) (RatFunc K) (∏ t' ∈ s, (c t').denom) * c t := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun t _ ↦ (c t).denom_ne_zero, fun t ht ↦ ?_⟩
  have hprod : (∏ t' ∈ s, (c t').denom) = (c t).denom * ∏ t' ∈ s.erase t, (c t').denom :=
    (Finset.mul_prod_erase s (fun t' ↦ (c t').denom) ht).symm
  have hnum_eq : algebraMap (Polynomial K) (RatFunc K) (c t).num =
      algebraMap (Polynomial K) (RatFunc K) (c t).denom * c t :=
    (mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (c t).denom_ne_zero)).symm.trans
      (by rw [RatFunc.num_div_denom])
  rw [map_mul, hprod, map_mul, hnum_eq]; ring

private lemma exists_clear_denom_mvPolynomial {K : Type*} [_root_.Field K] {n d : ℕ}
    {f : MvPolynomial (Fin n) (RatFunc K)} (hf : f.IsHomogeneous d) :
    ∃ (D : Polynomial K) (f₁ : MvPolynomial (Fin n) (Polynomial K)),
      D ≠ 0 ∧ f₁.IsHomogeneous d ∧
        MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) f₁ =
          MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * f := by
  classical
  obtain ⟨hD_ne, hclear⟩ := clear_denom_finset f.support f.coeff
  let f₁ : MvPolynomial (Fin n) (Polynomial K) := ∑ s ∈ f.support, MvPolynomial.monomial s
    ((f.coeff s).num * ∏ t ∈ f.support.erase s, (f.coeff t).denom)
  refine ⟨∏ s ∈ f.support, (f.coeff s).denom, f₁, hD_ne,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ MvPolynomial.isHomogeneous_monomial _
      (by rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hs)), ?_⟩
  conv_rhs => enter [2]; rw [← f.support_sum_monomial_coeff]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, hclear s hs]

private lemma poly_subst_deg_and_hom {K : Type*} [_root_.Field K] {n N d M B : ℕ}
    {f₁ : MvPolynomial (Fin n) (Polynomial K)} (hf₁ : f₁.IsHomogeneous d)
    (hB : ∀ s ∈ f₁.support, (f₁.coeff s).natDegree ≤ B)
    (P : Fin n → Polynomial (MvPolynomial (Fin N) K))
    (hP_deg : ∀ i, (P i).degree ≤ M) (hP_hom : ∀ i w, ((P i).coeff w).IsHomogeneous 1) :
    (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P f₁).degree ≤ (d * M + B : ℕ) ∧
      ∀ w, ((MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P f₁).coeff w).IsHomogeneous
        d := by
  let ι : Polynomial K →+* Polynomial (MvPolynomial (Fin N) K) :=
    Polynomial.mapRingHom MvPolynomial.C
  have hQ_eq := MvPolynomial.eval₂_eq' ι P f₁
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [hQ_eq]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hι_deg : (ι (f₁.coeff s)).degree ≤ B :=
      Polynomial.degree_map_le.trans
        (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hB s hs)))
    have hprod_deg : (∏ i : Fin n, P i ^ s i).degree ≤ (d * M : ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      have hcast :
          ∑ i : Fin n, s i • (M : WithBot ℕ) = ((∑ i : Fin n, s i * M : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul]; rfl
      refine (Finset.sum_le_sum fun i _ ↦ (Polynomial.degree_pow_le _ _).trans
        (nsmul_le_nsmul_right (hP_deg i) (s i))).trans_eq ?_
      rw [hcast, ← Finset.sum_mul, ← Finsupp.degree_eq_sum, Finsupp.degree_apply,
        ← hf₁.degree_eq_sum_deg_support hs]
    exact (Polynomial.degree_mul_le _ _).trans
      ((add_le_add hι_deg hprod_deg).trans_eq (congr_arg Nat.cast (Nat.add_comm B (d * M))))
  · rw [hQ_eq, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    have hι_hom (t : ℕ) : ((ι (f₁.coeff s)).coeff t).IsHomogeneous 0 := by
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact MvPolynomial.isHomogeneous_C (Fin N) ((f₁.coeff s).coeff t)
    have hone (t : ℕ) : ((1 : Polynomial (MvPolynomial (Fin N) K)).coeff t).IsHomogeneous 0 := by
      rcases eq_or_ne t 0 with rfl | ht
      · simp [MvPolynomial.isHomogeneous_one]
      · simp [Polynomial.coeff_one, ht, MvPolynomial.isHomogeneous_zero]
    have hprod_hom (t : ℕ) : ((∏ i : Fin n, P i ^ s i).coeff t).IsHomogeneous d := by
      simpa [← Finsupp.degree_eq_sum, Finsupp.degree_apply,
        ← hf₁.degree_eq_sum_deg_support hs] using
        prod_pow_proj_isHomogeneous (fun w Q ↦ Q.coeff w) hone poly_coeff_mul_isHomogeneous
          P hP_hom Finset.univ (fun i ↦ s i) t
    simpa using poly_coeff_mul_isHomogeneous hι_hom hprod_hom w

private noncomputable def ratFuncAnsatz (n S : ℕ) (K : Type*) [CommSemiring K] :
    Fin n → Polynomial (MvPolynomial (Fin (n * S)) K) :=
  fun i ↦ ∑ k : Fin S,
    Polynomial.C (MvPolynomial.X (finProdFinEquiv (i, k))) * Polynomial.X ^ (k : ℕ)

private lemma ratFuncAnsatz_degree_le {n M : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    (ratFuncAnsatz n (M + 1) K i).degree ≤ M :=
  (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
    (Polynomial.degree_C_mul_X_pow_le (k : ℕ) _).trans
      (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ k.2)))

private lemma ratFuncAnsatz_coeff_isHomogeneous {n S : ℕ} {K : Type*} [CommSemiring K]
    (i : Fin n) (w : ℕ) : ((ratFuncAnsatz n S K i).coeff w).IsHomogeneous 1 := by
  simp only [ratFuncAnsatz, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_boole]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  split_ifs
  · exact MvPolynomial.isHomogeneous_X K _
  · exact MvPolynomial.isHomogeneous_zero (Fin (n * S)) K 1

private lemma eval_ratFuncAnsatz_coeff {n S : ℕ} {K : Type*} [_root_.Field K]
    (y : Fin (n * S) → K) (i : Fin n) (k : Fin S) :
    (Polynomial.mapRingHom (MvPolynomial.eval y) (ratFuncAnsatz n S K i)).coeff k =
      y (finProdFinEquiv (i, k)) := by
  simp only [ratFuncAnsatz, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole, map_sum]
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact MvPolynomial.eval_X (finProdFinEquiv (i, k))
  · intro b _ hb
    have hne : (k : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_zero]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma eval_polySubst_eq_zero {K : Type*} [_root_.Field K] {n N d M B c : ℕ}
    {f₁ : MvPolynomial (Fin n) (Polynomial K)} {P : Fin n → Polynomial (MvPolynomial (Fin N) K)}
    (hQ_deg : (MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P f₁).degree ≤
      (d * M + B : ℕ))
    (hc : d * M + B < c) (y : Fin N → K)
    (hyeval : ∀ w < c,
      MvPolynomial.eval y
        ((MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P f₁).coeff w) = 0) :
    MvPolynomial.eval (Polynomial.mapRingHom (MvPolynomial.eval y) ∘ P) f₁ = 0 := by
  let ι : Polynomial K →+* Polynomial (MvPolynomial (Fin N) K) :=
    Polynomial.mapRingHom MvPolynomial.C
  let ev : Polynomial (MvPolynomial (Fin N) K) →+* Polynomial K :=
    Polynomial.mapRingHom (MvPolynomial.eval y)
  have hcomp : ev.comp ι = RingHom.id (Polynomial K) := by
    rw [show ev.comp ι = Polynomial.mapRingHom ((MvPolynomial.eval y).comp MvPolynomial.C) from
        Polynomial.mapRingHom_comp _ _,
      show (MvPolynomial.eval y).comp (MvPolynomial.C : K →+* MvPolynomial (Fin N) K) =
        RingHom.id K by ext a; exact MvPolynomial.eval_C a,
      Polynomial.mapRingHom_id]
  have hevQ : MvPolynomial.eval (ev ∘ P) f₁ = ev (MvPolynomial.eval₂ ι P f₁) :=
    ((MvPolynomial.hom_eval₂ f₁ ι ev P).trans (by rw [hcomp]; rfl)).symm
  rw [hevQ]
  ext w
  simp only [ev, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
  by_cases hw : w < c
  · exact hyeval w hw
  · have hw_gt : d * M + B < w := by omega
    rw [Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hQ_deg (WithBot.coe_lt_coe.mpr hw_gt)), map_zero]

private lemma ratFunc_ansatz_ne_zero {n S : ℕ} {K : Type*} [_root_.Field K]
    {y : Fin (n * S) → K} (hy0 : y ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) ∘
      (Polynomial.mapRingHom (MvPolynomial.eval y) ∘ ratFuncAnsatz n S K) ≠ 0 := by
  intro hv0
  apply hy0
  ext idx
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hpi : Polynomial.mapRingHom (MvPolynomial.eval y) (ratFuncAnsatz n S K i) = 0 :=
    RatFunc.algebraMap_injective K (by simpa using congr_fun hv0 i)
  have hk := congr_arg (fun q ↦ q.coeff k) hpi
  rw [eval_ratFuncAnsatz_coeff, Polynomial.coeff_zero] at hk
  exact hk

private lemma eval_clear_denom_eq_zero {n : ℕ} {K : Type*} [_root_.Field K]
    {D : Polynomial K} (hD_ne : D ≠ 0) {f : MvPolynomial (Fin n) (RatFunc K)}
    {f₁ : MvPolynomial (Fin n) (Polynomial K)}
    (hf₁_map : MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) f₁ =
      MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * f)
    {p : Fin n → Polynomial K} (hp_eval : MvPolynomial.eval p f₁ = 0) :
    MvPolynomial.eval (algebraMap (Polynomial K) (RatFunc K) ∘ p) f = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (RatFunc.algebraMap_ne_zero hD_ne)
  calc algebraMap (Polynomial K) (RatFunc K) D *
        MvPolynomial.eval (algebraMap (Polynomial K) (RatFunc K) ∘ p) f
    _ = MvPolynomial.eval (algebraMap (Polynomial K) (RatFunc K) ∘ p)
          (MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * f) := by
        simp [map_mul]
    _ = algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.eval p f₁) := by
        rw [← hf₁_map, MvPolynomial.eval_map,
          ← MvPolynomial.eval₂_comp (algebraMap (Polynomial K) (RatFunc K))]
    _ = 0 := by rw [hp_eval, map_zero]

end RatFuncHelpers

/-- **Tsen–Lang Rational Function Field Theorem (Strong $C_r$ Form)**: if `K` satisfies
`Field.IsStrongCr r K`, then `RatFunc K` satisfies `Field.IsStrongCr (r + 1) (RatFunc K)`. -/
theorem IsStrongCr.ratFunc_succ {r : ℕ} {K : Type*} [_root_.Field K] [_root_.Field.IsStrongCr r K] :
    _root_.Field.IsStrongCr (r + 1) (RatFunc K) where
  exists_ne_zero_eval_eq_zero {m n} d f hd hdn hf := by
    classical
    -- Step 1: Clear polynomial denominators across all `m` homogeneous forms.
    choose D f₁ hD_ne hf₁_hom hf₁_map using fun j : Fin m ↦ exists_clear_denom_mvPolynomial (hf j)
    let B : ℕ := Finset.univ.sup fun j : Fin m ↦
      (f₁ j).support.sup fun s ↦ ((f₁ j).coeff s).natDegree
    let M : ℕ := (B + 1) * ∑ j : Fin m, d j ^ r
    let S : ℕ := M + 1
    let N : ℕ := n * S
    let c (j : Fin m) : ℕ := d j * M + (B + 1)
    -- Step 2: Substitute degree-`M` polynomial ansätze and collect `K`-homogeneous coefficients.
    let P := ratFuncAnsatz n S K
    let Q (j : Fin m) : Polynomial (MvPolynomial (Fin N) K) :=
      MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P (f₁ j)
    have hQ_prop (j : Fin m) := poly_subst_deg_and_hom (M := M) (B := B) (hf₁_hom j)
      (fun s hs ↦ (Finset.le_sup (f := fun t ↦ ((f₁ j).coeff t).natDegree) hs).trans
        (Finset.le_sup (f := fun j' : Fin m ↦
          (f₁ j').support.sup fun t ↦ ((f₁ j').coeff t).natDegree) (Finset.mem_univ j)))
      P ratFuncAnsatz_degree_le ratFuncAnsatz_coeff_isHomogeneous
    let Idx := Σ j : Fin m, Fin (c j)
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let d' : Fin (Fintype.card Idx) → ℕ := fun idx ↦ d (eIdx.symm idx).1
    let F : Fin (Fintype.card Idx) → MvPolynomial (Fin N) K :=
      fun idx ↦ (Q (eIdx.symm idx).1).coeff (eIdx.symm idx).2
    -- Step 3: Verify the strong-`C_r` variable-count threshold and lift a nonzero `K`-solution.
    have hsum_lt : (∑ idx : Fin (Fintype.card Idx), d' idx ^ r) < N := by
      have hsum_eq :
          (∑ idx : Fin (Fintype.card Idx), d' idx ^ r) = (∑ j : Fin m, d j ^ (r + 1) + 1) * M := by
        rw [← eIdx.sum_comp]
        simp only [d', Equiv.symm_apply_apply]
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        calc ∑ j : Fin m, c j * d j ^ r
          _ = ∑ j : Fin m, (d j ^ (r + 1) * M + (B + 1) * d j ^ r) :=
              Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [pow_succ]; ring
          _ = (∑ j : Fin m, d j ^ (r + 1)) * M + M := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ j : Fin m, d j ^ (r + 1) + 1) * M := by ring
      calc (∑ idx : Fin (Fintype.card Idx), d' idx ^ r)
        _ = (∑ j : Fin m, d j ^ (r + 1) + 1) * M := hsum_eq
        _ ≤ n * M := Nat.mul_le_mul_right M hdn
        _ < n * (M + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) (by omega)
    obtain ⟨y, hy0, hyeval⟩ := _root_.Field.IsStrongCr.exists_ne_zero_eval_eq_zero (r := r) d' F
      (fun idx ↦ hd (eIdx.symm idx).1) hsum_lt
      (fun idx ↦ (hQ_prop (eIdx.symm idx).1).2 (eIdx.symm idx).2)
    let p : Fin n → Polynomial K := Polynomial.mapRingHom (MvPolynomial.eval y) ∘ P
    have hp_eval (j : Fin m) : MvPolynomial.eval p (f₁ j) = 0 :=
      eval_polySubst_eq_zero (hQ_prop j).1 (Nat.lt_succ_self (d j * M + B)) y fun w hw ↦ by
        have h := hyeval (eIdx ⟨j, ⟨w, hw⟩⟩)
        dsimp only [F] at h
        rwa [Equiv.symm_apply_apply] at h
    exact ⟨algebraMap (Polynomial K) (RatFunc K) ∘ p, ratFunc_ansatz_ne_zero hy0, fun j ↦
      eval_clear_denom_eq_zero (hD_ne j) (hf₁_map j) (hp_eval j)⟩

/-- Instance stepping `Field.IsStrongCr` from `r` on `K` to `r + 1` on `RatFunc K`. -/
instance instIsStrongCrRatFuncSucc (r : ℕ) (K : Type*) [_root_.Field K]
    [_root_.Field.IsStrongCr r K] : _root_.Field.IsStrongCr (r + 1) (RatFunc K) :=
  IsStrongCr.ratFunc_succ

/-- **Lang's Rational Function Field Theorem ($C_r$ Form)**: if `K` satisfies `Field.IsCr r K`,
then `RatFunc K` satisfies `Field.IsCr (r + 1) (RatFunc K)`. -/
theorem IsCr.ratFunc_succ {r : ℕ} {K : Type*} [_root_.Field K] [_root_.Field.IsCr r K] :
    _root_.Field.IsCr (r + 1) (RatFunc K) where
  exists_ne_zero_eval_eq_zero {n d} hd hdn {f} hf := by
    classical
    -- Step 1: Clear denominators and choose the polynomial ansatz degree bound `M`.
    obtain ⟨D, f₁, hD_ne, hf₁_hom, hf₁_map⟩ := exists_clear_denom_mvPolynomial hf
    let B : ℕ := f₁.support.sup fun s ↦ (f₁.coeff s).natDegree
    let M : ℕ := (B + 1) * d ^ r
    let s : ℕ := d * M + B + 1
    let N : ℕ := n * (M + 1)
    have hsN : s * d ^ r < N := calc
      s * d ^ r = (d * d ^ r + 1) * M := by dsimp only [s, M]; ring
      _ ≤ n * M := Nat.mul_le_mul_right M (by rwa [← pow_succ'])
      _ < n * (M + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) (lt_of_le_of_lt (Nat.zero_le _) hdn)
    -- Step 2: Apply Lang–Nagata's multi-form theorem over `K` to the `s` degree-`d` coefficients.
    let P := ratFuncAnsatz n (M + 1) K
    let Q : Polynomial (MvPolynomial (Fin N) K) :=
      MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C) P f₁
    have hQ_prop := poly_subst_deg_and_hom (M := M) (B := B) hf₁_hom
      (fun u hu ↦ Finset.le_sup (f := fun v ↦ (f₁.coeff v).natDegree) hu)
      P ratFuncAnsatz_degree_le ratFuncAnsatz_coeff_isHomogeneous
    obtain ⟨w, hw0, hweval⟩ := _root_.Field.IsCr.exists_common_ne_zero_eval_eq_zero (r := r) hd hsN
      (fun k : Fin s ↦ Q.coeff k) (fun k ↦ hQ_prop.2 k)
    let p : Fin n → Polynomial K := Polynomial.mapRingHom (MvPolynomial.eval w) ∘ P
    have hp_eval : MvPolynomial.eval p f₁ = 0 :=
      eval_polySubst_eq_zero hQ_prop.1 (Nat.lt_succ_self (d * M + B)) w fun k hk ↦
        hweval ⟨k, hk⟩
    exact ⟨algebraMap (Polynomial K) (RatFunc K) ∘ p, ratFunc_ansatz_ne_zero hw0,
      eval_clear_denom_eq_zero hD_ne hf₁_map hp_eval⟩

/-- Instance stepping `Field.IsCr` from `r` on `K` to `r + 1` on `RatFunc K`. -/
instance instIsCrRatFuncSucc (r : ℕ) (K : Type*) [_root_.Field K] [_root_.Field.IsCr r K] :
    _root_.Field.IsCr (r + 1) (RatFunc K) :=
  IsCr.ratFunc_succ

/-! ### Full Tsen–Lang transcendence-degree permanence -/

section TranscendencePermanence

private lemma trdeg_le_pred_of_adjoin_transcendental {F L : Type*} [_root_.Field F]
    [_root_.Field L] [Algebra F L] {s : ℕ} {x : L} (hx : Transcendental F x)
    (htr : Algebra.trdeg F L ≤ ((s + 1 : ℕ) : Cardinal)) :
    Algebra.trdeg F⟮x⟯ L ≤ (s : Cardinal) := by
  have htr_sum : 1 + Algebra.trdeg F⟮x⟯ L ≤ ((s + 1 : ℕ) : Cardinal) := by
    rw [← Transcendental.trdeg_adjoin_eq_one hx, trdeg_add_eq (A := L) F F⟮x⟯]; exact htr
  have hlt : Algebra.trdeg F⟮x⟯ L < ℵ₀ := by
    by_contra! hinf
    exact Cardinal.natCast_lt_aleph0.not_ge
      ((hinf.trans (add_comm (1 : Cardinal) _ ▸ le_self_add)).trans htr_sum)
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hk] at htr_sum ⊢
  have hcast : ((1 + k : ℕ) : Cardinal) ≤ ((s + 1 : ℕ) : Cardinal) := by
    simpa [Nat.cast_add] using htr_sum
  exact Nat.cast_le.mpr (by have := Nat.cast_le.mp hcast; omega)

private lemma trdeg_bot_le {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L] [Algebra K L]
    {s : ℕ} (htr : Algebra.trdeg K L ≤ (s : Cardinal)) :
    Algebra.trdeg (⊥ : IntermediateField K L) L ≤ (s : Cardinal) := by
  have hadd := trdeg_add_eq (A := L) K (⊥ : IntermediateField K L)
  rw [trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite K (⊥ : IntermediateField K L)),
    zero_add] at hadd
  exact hadd.trans_le htr

private lemma isStrongCr_add_of_trdeg_le_same_univ {L : Type v} [_root_.Field L] :
    ∀ (s : ℕ) {r₀ : ℕ} {F : Type v} [_root_.Field F] [Algebra F L] [_root_.Field.IsStrongCr r₀ F],
      Algebra.trdeg F L ≤ (s : Cardinal) → _root_.Field.IsStrongCr (r₀ + s) L
  | 0, r₀, F, _, _, _, htr => by
    have : Algebra.IsAlgebraic F L :=
      trdeg_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa only [Nat.cast_zero] using htr))
    simpa only [Nat.add_zero] using _root_.Field.IsStrongCr.of_isAlgebraic (r := r₀) (K := F) (L :=
      L)
  | s + 1, r₀, F, _, _, _, htr => by
    by_cases halg : Algebra.IsAlgebraic F L
    · exact (_root_.Field.IsStrongCr.of_isAlgebraic (r := r₀) (K := F) (L := L)).mono
        (Nat.le_add_right r₀ _)
    · obtain ⟨x, hx⟩ : ∃ x : L, Transcendental F x := by
        by_contra! hall; exact halg ⟨fun x ↦ not_not.mp (hall x)⟩
      let E : IntermediateField F L := F⟮x⟯
      have hE_cr : _root_.Field.IsStrongCr (r₀ + 1) E :=
        (RatFunc.algEquivOfTranscendental x hx).isStrongCr
      have hL := isStrongCr_add_of_trdeg_le_same_univ s (r₀ := r₀ + 1) (F := E)
        (trdeg_le_pred_of_adjoin_transcendental hx htr)
      rwa [Nat.add_right_comm, Nat.add_assoc] at hL

private lemma isCr_add_of_trdeg_le_same_univ {L : Type v} [_root_.Field L] :
    ∀ (s : ℕ) {r₀ : ℕ} {F : Type v} [_root_.Field F] [Algebra F L] [_root_.Field.IsCr r₀ F],
      Algebra.trdeg F L ≤ (s : Cardinal) → _root_.Field.IsCr (r₀ + s) L
  | 0, r₀, F, _, _, _, htr => by
    have : Algebra.IsAlgebraic F L :=
      trdeg_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by simpa only [Nat.cast_zero] using htr))
    simpa only [Nat.add_zero] using _root_.Field.IsCr.of_isAlgebraic (r := r₀) (K := F) (L := L)
  | s + 1, r₀, F, _, _, _, htr => by
    by_cases halg : Algebra.IsAlgebraic F L
    · exact (_root_.Field.IsCr.of_isAlgebraic (r := r₀) (K := F) (L := L)).mono
        (Nat.le_add_right r₀ _)
    · obtain ⟨x, hx⟩ : ∃ x : L, Transcendental F x := by
        by_contra! hall; exact halg ⟨fun x ↦ not_not.mp (hall x)⟩
      let E : IntermediateField F L := F⟮x⟯
      have hE_cr : _root_.Field.IsCr (r₀ + 1) E := (RatFunc.algEquivOfTranscendental x hx).isCr
      have hL := isCr_add_of_trdeg_le_same_univ s (r₀ := r₀ + 1) (F := E)
        (trdeg_le_pred_of_adjoin_transcendental hx htr)
      rwa [Nat.add_right_comm, Nat.add_assoc] at hL

/-- Relative Tsen–Lang permanence (strong $C_r$ form): if `K` satisfies `Field.IsStrongCr r₀ K` and
`L / K` has transcendence degree at most `s`, then `L` satisfies `Field.IsStrongCr (r₀ + s) L`. -/
theorem IsStrongCr.add_of_trdeg_le {r₀ s : ℕ} {K : Type u} {L : Type v} [_root_.Field K]
    [_root_.Field L] [Algebra K L] [_root_.Field.IsStrongCr r₀ K]
    (htr : Algebra.trdeg K L ≤ (s : Cardinal)) :
    _root_.Field.IsStrongCr (r₀ + s) L := by
  let F₀ : IntermediateField K L := ⊥
  have hF₀_cr : _root_.Field.IsStrongCr r₀ F₀ := (IntermediateField.botEquiv K L).symm.isStrongCr
  exact isStrongCr_add_of_trdeg_le_same_univ s (r₀ := r₀) (F := F₀) (trdeg_bot_le htr)

/-- **Tsen–Lang Theorem (Strong $C_r$ Form)**: every field extension `L` of transcendence degree at
most `r` over an algebraically closed field `k` satisfies `Field.IsStrongCr r L`. -/
theorem IsStrongCr.of_trdeg_le {r : ℕ} {k : Type u} {L : Type v} [_root_.Field k] [IsAlgClosed k]
    [_root_.Field L] [Algebra k L] (htr : Algebra.trdeg k L ≤ (r : Cardinal)) :
    _root_.Field.IsStrongCr r L := by
  simpa only [zero_add] using IsStrongCr.add_of_trdeg_le (r₀ := 0) (s := r) (K := k) (L := L) htr

/-- Every field extension `L` of transcendence degree at most `r` over a finite field `k` is
strongly $C_{r + 1}$. -/
theorem IsStrongCr.of_finite_of_trdeg_le {r : ℕ} {k : Type u} {L : Type v} [_root_.Field k]
    [Finite k] [_root_.Field L] [Algebra k L] (htr : Algebra.trdeg k L ≤ (r : Cardinal)) :
    _root_.Field.IsStrongCr (r + 1) L := by
  simpa only [Nat.add_comm] using
    IsStrongCr.add_of_trdeg_le (r₀ := 1) (s := r) (K := k) (L := L) htr

/-- Relative Tsen–Lang permanence ($C_r$ form): if `K` satisfies `Field.IsCr r₀ K` and `L / K` has
transcendence degree at most `s`, then `L` satisfies `Field.IsCr (r₀ + s) L`. -/
theorem IsCr.add_of_trdeg_le {r₀ s : ℕ} {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [_root_.Field.IsCr r₀ K] (htr : Algebra.trdeg K L ≤ (s : Cardinal)) :
    _root_.Field.IsCr (r₀ + s) L := by
  let F₀ : IntermediateField K L := ⊥
  have hF₀_cr : _root_.Field.IsCr r₀ F₀ := (IntermediateField.botEquiv K L).symm.isCr
  exact isCr_add_of_trdeg_le_same_univ s (r₀ := r₀) (F := F₀) (trdeg_bot_le htr)

/-- **Tsen–Lang Theorem ($C_r$ Form)**: every field extension `L` of transcendence degree at most
`r` over an algebraically closed field `k` satisfies `Field.IsCr r L`. -/
theorem IsCr.of_trdeg_le {r : ℕ} {k : Type u} {L : Type v} [_root_.Field k] [IsAlgClosed k]
    [_root_.Field L] [Algebra k L] (htr : Algebra.trdeg k L ≤ (r : Cardinal)) :
    _root_.Field.IsCr r L :=
  (IsStrongCr.of_trdeg_le htr).isCr

/-- Every field extension `L` of transcendence degree at most `r` over a finite field `k` is
$C_{r + 1}$. -/
theorem IsCr.of_finite_of_trdeg_le {r : ℕ} {k : Type u} {L : Type v} [_root_.Field k] [Finite k]
    [_root_.Field L] [Algebra k L] (htr : Algebra.trdeg k L ≤ (r : Cardinal)) :
    _root_.Field.IsCr (r + 1) L :=
  (IsStrongCr.of_finite_of_trdeg_le htr).isCr

end TranscendencePermanence

/-! ### Iterated rational function fields and strict separation at every level -/

/-- Bundled carrier-and-field recursion underlying `PaperLib.Field.IteratedRatFunc`. -/
@[expose]
noncomputable def IteratedRatFunc.bundled (k : Type u) [hk : _root_.Field k] :
    ℕ → Σ K : Type u, _root_.Field K
  | 0 => ⟨k, hk⟩
  | r + 1 =>
    let prev := IteratedRatFunc.bundled k r
    have : _root_.Field prev.1 := prev.2
    ⟨RatFunc prev.1, inferInstance⟩

/-- The `r`-fold iterated univariate rational function field over a field `k`, defined recursively
by `IteratedRatFunc 0 k = k` and `IteratedRatFunc (r + 1) k = RatFunc (IteratedRatFunc r k)`. -/
@[expose]
noncomputable def IteratedRatFunc (r : ℕ) (k : Type u) [_root_.Field k] : Type u :=
  (IteratedRatFunc.bundled k r).1

/-- Canonical `Field` instance on `PaperLib.Field.IteratedRatFunc r k`. -/
noncomputable instance instFieldIteratedRatFunc (r : ℕ) (k : Type u) [_root_.Field k] :
    _root_.Field (IteratedRatFunc r k) := (IteratedRatFunc.bundled k r).2

/-- Definitional base identity `IteratedRatFunc 0 k = k`. -/
theorem IteratedRatFunc.zero_eq (k : Type u) [_root_.Field k] : IteratedRatFunc 0 k = k := rfl

/-- Definitional step identity `IteratedRatFunc (r + 1) k = RatFunc (IteratedRatFunc r k)`. -/
theorem IteratedRatFunc.succ_eq (r : ℕ) (k : Type u) [_root_.Field k] :
    IteratedRatFunc (r + 1) k = RatFunc (IteratedRatFunc r k) := rfl

/-- Canonical ring equivalence `PaperLib.Field.IteratedRatFunc 0 k ≃+* k`. -/
@[expose]
noncomputable def IteratedRatFunc.zeroRingEquiv (k : Type u) [_root_.Field k] :
    IteratedRatFunc 0 k ≃+* k := RingEquiv.refl k

/-- Forward evaluation of `PaperLib.Field.IteratedRatFunc.zeroRingEquiv`. -/
theorem IteratedRatFunc.zeroRingEquiv_apply (k : Type u) [_root_.Field k]
    (x : IteratedRatFunc 0 k) : IteratedRatFunc.zeroRingEquiv k x = x := rfl

/-- Inverse evaluation of `PaperLib.Field.IteratedRatFunc.zeroRingEquiv`. -/
theorem IteratedRatFunc.zeroRingEquiv_symm_apply (k : Type u) [_root_.Field k] (x : k) :
    (IteratedRatFunc.zeroRingEquiv k).symm x = x := rfl

/-- Canonical ring equivalence
`PaperLib.Field.IteratedRatFunc (r + 1) k ≃+* RatFunc (PaperLib.Field.IteratedRatFunc r k)`. -/
@[expose]
noncomputable def IteratedRatFunc.succRingEquiv (r : ℕ) (k : Type u) [_root_.Field k] :
    IteratedRatFunc (r + 1) k ≃+* RatFunc (IteratedRatFunc r k) :=
  RingEquiv.refl (RatFunc (IteratedRatFunc r k))

/-- Forward evaluation of `PaperLib.Field.IteratedRatFunc.succRingEquiv`. -/
theorem IteratedRatFunc.succRingEquiv_apply (r : ℕ) (k : Type u) [_root_.Field k]
    (x : IteratedRatFunc (r + 1) k) : IteratedRatFunc.succRingEquiv r k x = x := rfl

/-- Inverse evaluation of `PaperLib.Field.IteratedRatFunc.succRingEquiv`. -/
theorem IteratedRatFunc.succRingEquiv_symm_apply (r : ℕ) (k : Type u) [_root_.Field k]
    (x : RatFunc (IteratedRatFunc r k)) :
    (IteratedRatFunc.succRingEquiv r k).symm x = x := rfl

/-- The `r`-fold iterated rational function field `PaperLib.Field.IteratedRatFunc r k` has the
same ring characteristic as `k`. -/
@[simp]
theorem IteratedRatFunc.ringChar_eq (r : ℕ) (k : Type u) [_root_.Field k] :
    ringChar (IteratedRatFunc r k) = ringChar k := by
  induction r with
  | zero =>
    rw [ringChar.eq_iff, ← (IteratedRatFunc.zeroRingEquiv k).symm.toRingHom.charP_iff_charP]
    exact ringChar.charP k
  | succ r ih =>
    rw [ringChar.eq_iff, ← (IteratedRatFunc.succRingEquiv r k).symm.toRingHom.charP_iff_charP,
      ← Algebra.charP_iff (IteratedRatFunc r k) (RatFunc (IteratedRatFunc r k)),
      ← ringChar.eq_iff]
    exact ih

/-- Over an algebraically closed field `k`, the `r`-fold iterated rational function field
`PaperLib.Field.IteratedRatFunc r k` satisfies
`Field.IsStrongCr r (PaperLib.Field.IteratedRatFunc r k)`. -/
theorem IsStrongCr.iteratedRatFunc (k : Type u) [_root_.Field k] [IsAlgClosed k] :
    ∀ r : ℕ, _root_.Field.IsStrongCr r (IteratedRatFunc r k)
  | 0 => (IteratedRatFunc.zeroRingEquiv k).symm.isStrongCr
  | r + 1 =>
    have : _root_.Field.IsStrongCr r (IteratedRatFunc r k) := IsStrongCr.iteratedRatFunc k r
    (IteratedRatFunc.succRingEquiv r k).symm.isStrongCr

/-- Instance making `PaperLib.Field.IteratedRatFunc r k` strongly $C_r$ over any algebraically
closed field `k`. -/
instance instIsStrongCrIteratedRatFunc (r : ℕ) (k : Type u) [_root_.Field k] [IsAlgClosed k] :
    _root_.Field.IsStrongCr r (IteratedRatFunc r k) := IsStrongCr.iteratedRatFunc k r

section AnisotropicNormic

private lemma eval₂_divX_of_coeff_zero {K : Type*} [CommRing K] {d N : ℕ}
    {g : MvPolynomial (Fin N) K} (hg : g.IsHomogeneous d) {pj : Fin N → Polynomial K}
    (h0 : ∀ i, (pj i).coeff 0 = 0) :
    pj = (fun i ↦ Polynomial.X * (pj i).divX) ∧
      MvPolynomial.eval₂ Polynomial.C pj g =
        Polynomial.X ^ d * MvPolynomial.eval₂ Polynomial.C (fun i ↦ (pj i).divX) g := by
  have hpj : pj = fun i ↦ Polynomial.X * (pj i).divX := funext fun i ↦ by
    have hdiv := Polynomial.X_mul_divX_add (pj i)
    rw [h0 i, map_zero, add_zero] at hdiv; exact hdiv.symm
  exact ⟨hpj, (congrArg (MvPolynomial.eval₂ Polynomial.C · g) hpj).trans
    (hg.eval₂_const_mul Polynomial.C _ Polynomial.X)⟩

private lemma poly_normic_anisotropic {K : Type*} [_root_.Field K] {d N : ℕ}
    {g : MvPolynomial (Fin N) K} (hg : g.IsHomogeneous d)
    (haniso : ∀ v : Fin N → K, MvPolynomial.eval v g = 0 → v = 0) :
    ∀ (B : ℕ) (p : Fin d → Fin N → Polynomial K),
      (∀ j i, (p j i).natDegree ≤ B) →
      (∑ j : Fin d, Polynomial.X ^ (j : ℕ) * MvPolynomial.eval₂ Polynomial.C (p j) g = 0) →
      ∀ j i, p j i = 0 := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro p hdeg hsum
    by_contra! hne
    obtain ⟨j₁, i₁, hp_ne⟩ := hne
    classical
    let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ ∃ i : Fin N, (p j i).coeff 0 ≠ 0
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · -- Step 1: When all constant terms vanish, factor `X` out of every `p j i` and descend.
      have hcoeff0 (j : Fin d) (i : Fin N) : (p j i).coeff 0 = 0 := by
        by_contra h0
        exact Finset.notMem_empty j (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, h0⟩)
      have hB_pos : 0 < B := by
        by_contra hB0
        have hdeg0 : (p j₁ i₁).natDegree = 0 :=
          Nat.eq_zero_of_le_zero (by have := hdeg j₁ i₁; omega)
        exact hp_ne ((Polynomial.eq_C_of_natDegree_eq_zero hdeg0).trans
          (by rw [hcoeff0 j₁ i₁, map_zero]))
      let q : Fin d → Fin N → Polynomial K := fun j i ↦ (p j i).divX
      have hq_deg (j : Fin d) (i : Fin N) : (q j i).natDegree ≤ B - 1 := by
        dsimp only [q]; rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        exact Nat.sub_le_sub_right (hdeg j i) 1
      have hq_sum :
          ∑ j : Fin d, Polynomial.X ^ (j : ℕ) * MvPolynomial.eval₂ Polynomial.C (q j) g = 0 := by
        have hmul : Polynomial.X ^ d *
            (∑ j : Fin d, Polynomial.X ^ (j : ℕ) * MvPolynomial.eval₂ Polynomial.C (q j) g) =
              0 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
          rw [(eval₂_divX_of_coeff_zero hg (hcoeff0 j)).2]; ring
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d Polynomial.X_ne_zero)
      have hq_zero : (p j₁ i₁).divX = 0 := ih (B - 1) (by omega) q hq_deg hq_sum j₁ i₁
      exact hp_ne (by rw [congr_fun (eval₂_divX_of_coeff_zero hg (hcoeff0 j₁)).1 i₁,
        hq_zero, mul_zero])
    · -- Step 2: Take the least `j₀` with nonzero constant term and isolate the `X^j₀` term.
      let j₀ : Fin d := S.min' hS_ne
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
      have hcoeff_sum := congr_arg (fun Q : Polynomial K ↦ Q.coeff (j₀ : ℕ)) hsum
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single j₀] at hcoeff_sum
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          Nat.sub_self] at hcoeff_sum
        have hconst : (MvPolynomial.eval₂ Polynomial.C (p j₀) g).coeff 0 =
            MvPolynomial.eval (fun i ↦ (p j₀ i).coeff 0) g := by
          change Polynomial.constantCoeff (MvPolynomial.eval₂ Polynomial.C (p j₀) g) = _
          have hhom := MvPolynomial.hom_eval₂ g Polynomial.C Polynomial.constantCoeff (p j₀)
          rwa [show Polynomial.constantCoeff.comp (Polynomial.C : K →+* Polynomial K) =
            RingHom.id K by ext c; simp] at hhom
        rw [hconst] at hcoeff_sum
        exact hi₀ (congr_fun (haniso _ hcoeff_sum) i₀)
      · intro j _ hj_ne
        rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
        · have h0 (i : Fin N) : (p j i).coeff 0 = 0 := by
            by_contra hnz
            exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hnz⟩))
              hj_lt
          rw [(eval₂_divX_of_coeff_zero hg h0).2, ← mul_assoc, ← pow_add,
            Polynomial.coeff_X_pow_mul']
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by have := j₀.2; omega)
        · rw [Polynomial.coeff_X_pow_mul']
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_gt hj_gt)
      · exact fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀

private lemma exists_anisotropic_ratFunc {K : Type*} [_root_.Field K] {d N : ℕ}
    {g : MvPolynomial (Fin N) K} (hg : g.IsHomogeneous d)
    (haniso : ∀ v : Fin N → K, MvPolynomial.eval v g = 0 → v = 0) :
    ∃ g' : MvPolynomial (Fin (N * d)) (RatFunc K),
      g'.IsHomogeneous d ∧ ∀ u : Fin (N * d) → RatFunc K, MvPolynomial.eval u g' = 0 → u = 0 := by
  classical
  -- Step 1: Form `g' = ∑ j, X^j * g(x^{(j)})` over `RatFunc K`.
  let gK : MvPolynomial (Fin N) (RatFunc K) := MvPolynomial.map (algebraMap K (RatFunc K)) g
  let g' : MvPolynomial (Fin (N * d)) (RatFunc K) :=
    ∑ j : Fin d, MvPolynomial.C ((RatFunc.X : RatFunc K) ^ (j : ℕ)) *
      MvPolynomial.rename (fun i : Fin N ↦ finProdFinEquiv (i, j)) gK
  refine ⟨g', MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    ((hg.map (algebraMap K (RatFunc K))).rename_isHomogeneous).C_mul _, fun u hu ↦ ?_⟩
  -- Step 2: Clear common polynomial denominators across `u` and apply `poly_normic_anisotropic`.
  obtain ⟨hD_ne, hclear⟩ := clear_denom_finset Finset.univ u
  let D : Polynomial K := ∏ idx : Fin (N * d), (u idx).denom
  let Pflat (idx : Fin (N * d)) : Polynomial K :=
    (u idx).num * ∏ idx' ∈ Finset.univ.erase idx, (u idx').denom
  let p : Fin d → Fin N → Polynomial K := fun j i ↦ Pflat (finProdFinEquiv (i, j))
  have hp_sum :
      ∑ j : Fin d, Polynomial.X ^ (j : ℕ) * MvPolynomial.eval₂ Polynomial.C (p j) g = 0 := by
    apply RatFunc.algebraMap_injective K; rw [map_zero, map_sum]
    have hterm (j : Fin d) :
        algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.X ^ (j : ℕ) * MvPolynomial.eval₂ Polynomial.C (p j) g) =
        (algebraMap (Polynomial K) (RatFunc K) D) ^ d *
          ((RatFunc.X : RatFunc K) ^ (j : ℕ) *
            MvPolynomial.eval (fun i : Fin N ↦ u (finProdFinEquiv (i, j))) gK) := by
      rw [map_mul, map_pow, RatFunc.algebraMap_X]
      have hev_poly :
          algebraMap (Polynomial K) (RatFunc K) (MvPolynomial.eval₂ Polynomial.C (p j) g) =
            MvPolynomial.eval (fun i : Fin N ↦
              algebraMap (Polynomial K) (RatFunc K) D * u (finProdFinEquiv (i, j))) gK := by
        have hhom := MvPolynomial.hom_eval₂ g Polynomial.C
          (algebraMap (Polynomial K) (RatFunc K)) (p j)
        rw [hhom, show (algebraMap (Polynomial K) (RatFunc K)).comp Polynomial.C =
          algebraMap K (RatFunc K) by ext c; exact RatFunc.algebraMap_C c, ← MvPolynomial.eval_map]
        exact congrArg (MvPolynomial.eval · gK)
          (funext fun i ↦ hclear _ (Finset.mem_univ (finProdFinEquiv (i, j))))
      have hscale : MvPolynomial.eval (fun i : Fin N ↦
            algebraMap (Polynomial K) (RatFunc K) D * u (finProdFinEquiv (i, j))) gK =
          (algebraMap (Polynomial K) (RatFunc K) D) ^ d *
            MvPolynomial.eval (fun i : Fin N ↦ u (finProdFinEquiv (i, j))) gK :=
        (hg.map (algebraMap K (RatFunc K))).eval₂_const_mul (RingHom.id (RatFunc K))
          (fun i : Fin N ↦ u (finProdFinEquiv (i, j))) (algebraMap (Polynomial K) (RatFunc K) D)
      rw [hev_poly, hscale]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hg'_eval : (∑ j : Fin d, (RatFunc.X : RatFunc K) ^ (j : ℕ) *
        MvPolynomial.eval (fun i : Fin N ↦ u (finProdFinEquiv (i, j))) gK) =
        MvPolynomial.eval u g' := by
      dsimp only [g']; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename]; rfl
    rw [hg'_eval, hu, mul_zero]
  have hp_zero := poly_normic_anisotropic hg haniso
    (Finset.univ.sup fun idx : Fin (N * d) ↦ (Pflat idx).natDegree) p
    (fun j i ↦ Finset.le_sup (f := fun idx : Fin (N * d) ↦ (Pflat idx).natDegree)
      (Finset.mem_univ (finProdFinEquiv (i, j)))) hp_sum
  ext idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have h0 : (u (finProdFinEquiv (i, j))).num *
      ∏ t' ∈ Finset.univ.erase (finProdFinEquiv (i, j)), (u t').denom = 0 := hp_zero j i
  have hmul : algebraMap (Polynomial K) (RatFunc K) D * u (finProdFinEquiv (i, j)) = 0 := by
    rw [← hclear _ (Finset.mem_univ _), h0, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (RatFunc.algebraMap_ne_zero hD_ne)

end AnisotropicNormic

/-- For every field `k`, every `r : ℕ`, and every positive degree `d > 0`,
`PaperLib.Field.IteratedRatFunc r k` admits an anisotropic homogeneous polynomial `g` of degree
`d` in `d ^ r` variables (`MvPolynomial.eval v g = 0 ↔ v = 0`). -/
theorem IteratedRatFunc.exists_isHomogeneous_eval_eq_zero_iff (r : ℕ) (k : Type u) [_root_.Field k]
    {d : ℕ} (hd : 0 < d) :
    ∃ g : MvPolynomial (Fin (d ^ r)) (IteratedRatFunc r k),
      g.IsHomogeneous d ∧
        ∀ v : Fin (d ^ r) → IteratedRatFunc r k, MvPolynomial.eval v g = 0 ↔ v = 0 := by
  suffices h : ∃ g : MvPolynomial (Fin (d ^ r)) (IteratedRatFunc r k),
      g.IsHomogeneous d ∧
        ∀ v : Fin (d ^ r) → IteratedRatFunc r k, MvPolynomial.eval v g = 0 → v = 0 by
    obtain ⟨g, hg, haniso⟩ := h
    exact ⟨g, hg, fun v ↦ ⟨haniso v, fun hv ↦ hv ▸ hg.eval_zero hd⟩⟩
  induction r with
  | zero =>
    let idx0 : Fin (d ^ 0) := ⟨0, by simp⟩
    let g₀ : MvPolynomial (Fin (d ^ 0)) (IteratedRatFunc 0 k) := MvPolynomial.X idx0 ^ d
    refine ⟨g₀, MvPolynomial.isHomogeneous_X_pow idx0 d, fun v hv ↦ ?_⟩
    have hv0 : v idx0 = 0 :=
      eq_zero_of_pow_eq_zero (by dsimp only [g₀] at hv; rwa [map_pow, MvPolynomial.eval_X] at hv)
    ext idx
    have hidx : idx = idx0 := Fin.ext (Nat.lt_one_iff.mp (by simpa only [pow_zero] using idx.2))
    rw [hidx, hv0, Pi.zero_apply]
  | succ r ih =>
    obtain ⟨g, hg, haniso⟩ := ih
    obtain ⟨g', hg'_hom, hg'_aniso⟩ := exists_anisotropic_ratFunc hg haniso
    let eFin : Fin (d ^ r * d) ≃ Fin (d ^ (r + 1)) :=
      Equiv.cast (congrArg Fin (Nat.pow_succ d r).symm)
    refine ⟨MvPolynomial.rename eFin g', hg'_hom.rename_isHomogeneous, fun v hv ↦ ?_⟩
    let v' : Fin (d ^ (r + 1)) → RatFunc (IteratedRatFunc r k) := v
    have hv' : MvPolynomial.eval v' (MvPolynomial.rename eFin g') = 0 := hv
    rw [MvPolynomial.eval_rename] at hv'
    have hu0 := hg'_aniso (v' ∘ eFin) hv'
    ext idx; obtain ⟨i, rfl⟩ := eFin.surjective idx; exact congr_fun hu0 i

/-- Contrapositive form: for every field `k`, `r : ℕ`, and `d > 0`,
`PaperLib.Field.IteratedRatFunc r k` admits a degree-`d` homogeneous polynomial in `d ^ r`
variables with no nonzero zeros. -/
theorem IteratedRatFunc.exists_isHomogeneous_forall_eval_ne_zero (r : ℕ) (k : Type u)
    [_root_.Field k] {d : ℕ} (hd : 0 < d) :
    ∃ g : MvPolynomial (Fin (d ^ r)) (IteratedRatFunc r k),
      g.IsHomogeneous d ∧
        ∀ v : Fin (d ^ r) → IteratedRatFunc r k, v ≠ 0 → MvPolynomial.eval v g ≠ 0 := by
  obtain ⟨g, hg, hiff⟩ := IteratedRatFunc.exists_isHomogeneous_eval_eq_zero_iff r k hd
  exact ⟨g, hg, fun v hv0 hvev ↦ hv0 ((hiff v).mp hvev)⟩

/-- For every field `k` and every `r : ℕ`, `PaperLib.Field.IteratedRatFunc (r + 1) k` does
**not** satisfy `Field.IsCr r`, witnessed at `d = 2` by an anisotropic quadratic form in
`2 ^ (r + 1)` variables. -/
theorem not_isCr_iteratedRatFunc_succ (r : ℕ) (k : Type u) [_root_.Field k] :
    ¬ _root_.Field.IsCr r (IteratedRatFunc (r + 1) k) := by
  intro hCr
  obtain ⟨g, hg_hom, hg_aniso⟩ :=
    IteratedRatFunc.exists_isHomogeneous_forall_eval_ne_zero (r + 1) k (d := 2) zero_lt_two
  obtain ⟨v, hv0, hveval⟩ := hCr.exists_ne_zero_eval_eq_zero zero_lt_two
    (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self r)) hg_hom
  exact hg_aniso v hv0 hveval

/-- **Strict Separation of Lang's $C_r$ Hierarchy**: over every algebraically closed field `k` and
every `r : ℕ`, `PaperLib.Field.IteratedRatFunc (r + 1) k` is strongly $C_{r + 1}$ and $C_{r + 1}$,
yet not $C_r$. -/
theorem isStrongCr_succ_and_not_isCr_iteratedRatFunc (r : ℕ) (k : Type u) [_root_.Field k]
    [IsAlgClosed k] :
    _root_.Field.IsStrongCr (r + 1) (IteratedRatFunc (r + 1) k) ∧
      _root_.Field.IsCr (r + 1) (IteratedRatFunc (r + 1) k) ∧
      ¬ _root_.Field.IsCr r (IteratedRatFunc (r + 1) k) :=
  ⟨inferInstance, inferInstance, not_isCr_iteratedRatFunc_succ r k⟩

/-- Concrete characteristic-zero separation witness over `ℂ` at every level `r : ℕ`. -/
theorem isStrongCr_succ_and_not_isCr_iteratedRatFunc_complex (r : ℕ) :
    _root_.Field.IsStrongCr (r + 1) (IteratedRatFunc (r + 1) ℂ) ∧
      _root_.Field.IsCr (r + 1) (IteratedRatFunc (r + 1) ℂ) ∧
      ¬ _root_.Field.IsCr r (IteratedRatFunc (r + 1) ℂ) :=
  isStrongCr_succ_and_not_isCr_iteratedRatFunc r ℂ

/-- Concrete characteristic-two separation witness over `AlgebraicClosure (ZMod 2)` at every
level `r : ℕ`. -/
theorem isStrongCr_succ_and_not_isCr_iteratedRatFunc_algClosure_zmod_two (r : ℕ) :
    _root_.Field.IsStrongCr (r + 1) (IteratedRatFunc (r + 1) (AlgebraicClosure (ZMod 2))) ∧
      _root_.Field.IsCr (r + 1) (IteratedRatFunc (r + 1) (AlgebraicClosure (ZMod 2))) ∧
      ¬ _root_.Field.IsCr r (IteratedRatFunc (r + 1) (AlgebraicClosure (ZMod 2))) :=
  isStrongCr_succ_and_not_isCr_iteratedRatFunc r (AlgebraicClosure (ZMod 2))

/-- At every level `r : ℕ`, there exists a field in `Type` that is strongly $C_{r + 1}$ and
$C_{r + 1}$ yet not $C_r$. -/
theorem exists_isStrongCr_succ_and_not_isCr (r : ℕ) :
    ∃ (K : Type) (_ : _root_.Field K),
      _root_.Field.IsStrongCr (r + 1) K ∧ _root_.Field.IsCr (r + 1) K ∧ ¬ _root_.Field.IsCr r K :=
  ⟨IteratedRatFunc (r + 1) ℂ, inferInstance,
    isStrongCr_succ_and_not_isCr_iteratedRatFunc_complex r⟩

end Field

namespace RatFunc

/-- For every field `k`, the two-variable rational function field `RatFunc (RatFunc k)` is not
$C_1$. -/
theorem not_isC1_ratFunc (k : Type u) [_root_.Field k] :
    ¬ _root_.Field.IsC1 (RatFunc (RatFunc k)) := fun hC1 ↦
  Field.not_isCr_iteratedRatFunc_succ 1 k ((_root_.Field.isCr_one_iff_isC1 _).mpr hC1)

end RatFunc

end PaperLib

end
