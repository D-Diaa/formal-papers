module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffSmoothCurve

/-!
# Khosla--Farkas Maximal Quadric Rank at Brill--Noether Number $\rho = 0$

Under standard Lean axioms, quadratic section multiplication rank bounds and the Khosla--Farkas
maximal quadric rank theorem on regular proper curves `RegularProperCurveCat k` at Brill--Noether
number $\rho(g, r, d) = 0$:

1. **Symmetric multiplication rank upper bound**: for any function field `F / k` and divisor `D`
   with `Divisor.dim D = r + 1`, the quadratic multiplication map `L(D) ⊗_k L(D) → L(2D)` has rank
   at most `min ((r + 2).choose 2) (Divisor.dim (D + D))`
   (`finrank_range_riemannRochMulLinearMap_self_le`).
2. **Khosla--Farkas Maximal Quadric Rank Theorem (`khoslaFarkas_maximalQuadricRank`)**: maximal
   quadric rank on `RegularProperCurveCat k` at $\rho(g, r, d) = 0$ ($r \ge 2$, $s \ge 1$), proved
   under standard Lean axioms via `BirkhoffSmoothCurve`, with bundled consequences
   `khoslaFarkas_quadricRank_corollaries`, Veronese and $\mathbb{P}^1$ base cases
   (`finrank_range_polyMul_degreeLT`, `projectiveLineCurve_maximalRank_zero`), and Klein-quartic
   sharpness at $r = 0$ (`not_maximalRank_formula_at_r_zero_kleinQuartic`).

## Main results

* `PaperLib.AlgebraicGeometry.Moduli.finrank_range_riemannRochMulLinearMap_self_le`
* `PaperLib.AlgebraicGeometry.Moduli.khoslaFarkas_maximalQuadricRank`,
  `PaperLib.AlgebraicGeometry.Moduli.khoslaFarkas_quadricRank_corollaries`
* `PaperLib.AlgebraicGeometry.Moduli.finrank_range_polyMul_degreeLT`,
  `PaperLib.AlgebraicGeometry.Moduli.projectiveLineCurve_maximalRank_zero`,
  `PaperLib.AlgebraicGeometry.Moduli.not_maximalRank_formula_at_r_zero_kleinQuartic`

## References

* D. Khosla, *Moduli spaces of curves with linear series and the slope conjecture*,
  arXiv:math/0608024 (2006), DOI `10.48550/arxiv.math/0608024`; published in Forum Math. **19**
  (2007), no. 4, 633--668, DOI `10.1515/FORUM.2007.026`.
* G. Farkas and M. Popa, *Effective divisors on $\overline{\mathcal{M}}_g$, curves on $K3$
  surfaces, and the slope conjecture*, J. Algebraic Geom. **14** (2005), no. 2, 241--267,
  DOI `10.1090/s1056-3911-04-00392-3`.
* G. Farkas, *Syzygies of curves and the effective cone of $\overline{\mathcal{M}}_g$*, Duke Math.
  J. **135** (2006), no. 1, 53--98, DOI `10.1215/s0012-7094-06-13512-3`.
* G. Farkas, *Koszul divisors on moduli spaces of curves*, Amer. J. Math. **131** (2009), no. 3,
  819--867, DOI `10.1353/ajm.0.0053`.
* J. Harris and I. Morrison, *Moduli of Curves*, Graduate Texts in Mathematics **187**, Springer,
  1998, DOI `10.1007/b98867`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves*,
  Vol. I, Grundlehren der mathematischen Wissenschaften **267**, Springer, 1985,
  DOI `10.1007/978-1-4757-5323-3`.
* E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves*, Vol. II,
  Grundlehren der mathematischen Wissenschaften **268**, Springer, 2011,
  DOI `10.1007/978-3-540-69392-5`.
-/

public section

open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry PaperLib.AlgebraicGeometry.Curves
open scoped PaperLib.AlgebraicGeometry.Curves

section SymmetricMultiplicationRank

private lemma card_upperTriangular_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).card = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    let S := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p ↦ p.1 ≤ p.2)
    let S₀ := S.filter (fun p ↦ p.2 = Fin.last k)
    let S₁ := S.filter (fun p ↦ p.2 ≠ Fin.last k)
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S₀ ∪ S₁ = S := Finset.filter_union_filter_not_eq _ _
    have hcard0 : S₀.card = k + 1 := by
      have hbij : S₀.card = (Finset.univ : Finset (Fin (k + 1))).card :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦
            Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
          (fun i _ ↦ ⟨(i, Fin.last k),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last i⟩, rfl⟩,
            rfl⟩)
      simpa using hbij
    have hcard1 : S₁.card = (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≤ p.2).card := by
      refine Finset.card_bij (fun p hp ↦ (⟨p.1.val, ?_⟩, ⟨p.2.val, ?_⟩))
        (fun p hp ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext
          (Fin.ext (congrArg (fun x : Fin k × Fin k ↦ x.1.val) h))
          (Fin.ext (congrArg (fun x : Fin k × Fin k ↦ x.2.val) h)))
        (fun q hq ↦ ⟨(q.1.castSucc, q.2.castSucc), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
            Fin.castSucc_ne_last q.2⟩, by ext <;> rfl⟩)
      · have hle := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hne := (Finset.mem_filter.mp hp).2
        have : p.2.val ≠ k := fun h ↦ hne (Fin.ext h)
        have := p.2.isLt; exact lt_of_le_of_lt hle (by omega)
      · have hne := (Finset.mem_filter.mp hp).2
        have : p.2.val ≠ k := fun h ↦ hne (Fin.ext h)
        have := p.2.isLt; omega
    change S.card = (k + 2).choose 2
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1, ih,
      Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

/-- **Under standard Lean axioms, symmetric multiplication rank upper bound**: for any function
field `F / k` and
divisor `D` with `Divisor.dim D = r + 1`, the quadratic section multiplication map
`L(D) ⊗_k L(D) → L(2D)` has rank at most `min ((r + 2).choose 2) (Divisor.dim (D + D))`. -/
theorem finrank_range_riemannRochMulLinearMap_self_le {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (D : TauCeti.Divisor k F) {r : ℕ}
    (hD : TauCeti.Divisor.dim D = r + 1) :
    Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) ≤
      min ((r + 2).choose 2) (TauCeti.Divisor.dim (D + D)) := by
  let _ := TauCeti.finiteDimensional_riemannRochSpace hF D
  let _ := TauCeti.finiteDimensional_riemannRochSpace hF (D + D)
  refine le_min ?_ (by rw [TauCeti.Divisor.dim_def]; exact Submodule.finrank_le _)
  let b : Module.Basis (Fin (r + 1)) k (TauCeti.riemannRochSpace D) :=
    Module.finBasisOfFinrankEq k _ (by rwa [← TauCeti.Divisor.dim_def])
  let S : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let φ : (S → k) →ₗ[k] TauCeti.riemannRochSpace (D + D) :=
    { toFun := fun v ↦
        ∑ p : S, v p • TauCeti.Divisor.riemannRochMulLinearMap D D (b p.1.1 ⊗ₜ[k] b p.1.2)
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hmem_pair : ∀ i j : Fin (r + 1),
      TauCeti.Divisor.riemannRochMulLinearMap D D (b i ⊗ₜ[k] b j) ∈ LinearMap.range φ := by
    intro i j
    rcases le_total i j with hij | hji
    · let p : S := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      refine ⟨fun q ↦ if q = p then 1 else 0, ?_⟩
      simp [φ, p]
    · let p : S := ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩
      refine ⟨fun q ↦ if q = p then 1 else 0, ?_⟩
      change (∑ q : S, (if q = p then (1 : k) else 0) •
        TauCeti.Divisor.riemannRochMulLinearMap D D (b q.1.1 ⊗ₜ[k] b q.1.2)) = _
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Subtype.ext (mul_comm (b j : F) (b i : F))
  have hle : LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D) ≤ LinearMap.range φ := by
    rintro _ ⟨t, rfl⟩
    refine TensorProduct.inductionOn t (fun f g ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    rw [← b.sum_repr f, ← b.sum_repr g, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hterm : TauCeti.Divisor.riemannRochMulLinearMap D D
        (((b.repr f) i • b i) ⊗ₜ[k] ((b.repr g) j • b j)) =
        ((b.repr f) i * (b.repr g) j) •
          TauCeti.Divisor.riemannRochMulLinearMap D D (b i ⊗ₜ[k] b j) := by
      ext
      simp only [TauCeti.Divisor.riemannRochMulLinearMap_tmul, SetLike.val_smul,
        Algebra.smul_def, map_mul]
      ring
    rw [hterm]
    exact Submodule.smul_mem _ _ (hmem_pair i j)
  calc Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D))
      ≤ Module.finrank k (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (S → k) := LinearMap.finrank_range_le φ
    _ = Fintype.card S := Module.finrank_fintype_fun_eq_card k
    _ = S.card := Fintype.card_coe S
    _ = (r + 2).choose 2 := card_upperTriangular_fin (r + 1)

end SymmetricMultiplicationRank

section KhoslaFarkasMaximalRankPillar

/-- **Khosla--Farkas Maximal Quadric Rank Theorem at $\rho = 0$** (Khosla 2007, Forum Math. 19,
633--668; Farkas 2009, Amer. J. Math. 131, 819--867; Jensen--Payne 2016, Algebra & Number Theory
10, 1601--1640; Larson 2017): over any algebraically closed field `k` of characteristic zero and
integers `2 ≤ r`, `1 ≤ s` (`g = rs + s`, `d = rs + r`, so `ρ(g, r, d) = 0`), there exist a
regular proper curve `C` of genus `g` over `k` and a divisor `D` of degree `d` on `C` with
`ℓ(D) = r + 1`, `ℓ(2D) = 2d + 1 - g`, and quadratic multiplication map
`L(D) ⊗_k L(D) → L(2D)` of maximal rank `min ((r + 2).choose 2) (2 * d + 1 - g)`. -/
theorem khoslaFarkas_maximalQuadricRank
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = khoslaGenus r s ∧
      TauCeti.Divisor.degree D = (khoslaDegree r s : ℤ) ∧
      TauCeti.Divisor.dim D = r + 1 ∧
      TauCeti.Divisor.dim (D + D) = 2 * khoslaDegree r s + 1 - khoslaGenus r s ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s) :=
  _root_.AlgebraicGeometry.khoslaFarkas_maximalQuadricRank_proof k hr hs

/-- **Khosla--Farkas maximal quadric rank corollaries at $\rho = 0$**: over any algebraically
closed field `k` of characteristic zero:
1. *(Surjective quadric kernel dimension)* for $2 \le r$, $1 \le s$ with
   $0 \le \mathrm{khoslaQuadricExpectedDim}\ r\ s$, quadratic multiplication surjects onto `L(2D)`
   with symmetric kernel deficit `khoslaQuadricExpectedDim r s` (vanishing iff $r = 2s$, equal to
   $2$ iff $(r, s) = (5, 2)$ for $r \ge 3$);
2. *(Farkas--Popa genus-$10$ witness, $(r, s) = (4, 2)$)* there exist a genus-$10$ regular proper
   curve `C` and degree-$12$ divisor `D` with $\ell(D) = 5$, $\ell(2D) = 15$, and surjective
   quadratic multiplication of rank $15$;
3. *(Diagonal $r = s \ge 2$ non-surjectivity)* at $g = d = r(r + 1)$, there exist a curve `C` and
   divisor `D` with $\ell(D) = r + 1$, $\ell(2D) = r(r + 1) + 1$, quadratic multiplication rank
   $\binom{r + 2}{2}$, and strict non-surjectivity onto `L(2D)`. -/
theorem khoslaFarkas_quadricRank_corollaries
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    (∀ {r s : ℕ}, 2 ≤ r → 1 ≤ s → 0 ≤ khoslaQuadricExpectedDim r s →
      ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
          (D : TauCeti.Divisor k C.toScheme.functionField),
        C.toScheme.genus k = khoslaGenus r s ∧
        Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D) ∧
        (((r + 2).choose 2 : ℤ) -
          (Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) : ℤ) =
            khoslaQuadricExpectedDim r s) ∧
        (khoslaQuadricExpectedDim r s = 0 ↔ r = 2 * s) ∧
        (3 ≤ r → (khoslaQuadricExpectedDim r s = 2 ↔ r = 5 ∧ s = 2))) ∧
    (∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = 10 ∧
      TauCeti.Divisor.degree D = 12 ∧
      TauCeti.Divisor.dim D = 5 ∧
      TauCeti.Divisor.dim (D + D) = 15 ∧
      Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D) ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) = 15) ∧
    (∀ {r : ℕ}, 2 ≤ r →
      ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
          (D : TauCeti.Divisor k C.toScheme.functionField),
        C.toScheme.genus k = r * (r + 1) ∧
        TauCeti.Divisor.degree D = ((r * (r + 1) : ℕ) : ℤ) ∧
        TauCeti.Divisor.dim D = r + 1 ∧
        TauCeti.Divisor.dim (D + D) = r * (r + 1) + 1 ∧
        Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
          (r + 2).choose 2 ∧
        ¬ Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D)) := by
  refine ⟨fun {r s} hr hs hnonneg ↦ ?_, ?_, fun {r} hr ↦ ?_⟩
  · obtain ⟨C, D, hgen, _, _, hdim2D, hrk⟩ := khoslaFarkas_maximalQuadricRank k hr hs
    have hle_int : (2 * (khoslaDegree r s : ℤ) + 1 - (khoslaGenus r s : ℤ)) ≤
        ((r + 2).choose 2 : ℤ) := by
      rw [khoslaQuadricExpectedDim_def] at hnonneg; linarith
    have hg_le : khoslaGenus r s ≤ 2 * khoslaDegree r s + 1 := by
      rw [khoslaGenus_def, khoslaDegree_def]; nlinarith
    have hle_nat : 2 * khoslaDegree r s + 1 - khoslaGenus r s ≤ (r + 2).choose 2 := by omega
    have hrk_eq : Module.finrank k
        (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        2 * khoslaDegree r s + 1 - khoslaGenus r s := by rwa [min_eq_right hle_nat] at hrk
    let _ := TauCeti.finiteDimensional_riemannRochSpace (Curves.isFunctionField C) (D + D)
    have hsurj : Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D) := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [hrk_eq, ← hdim2D, TauCeti.Divisor.dim_def])
    refine ⟨C, D, hgen, hsurj, ?_, khoslaQuadricExpectedDim_eq_zero_iff hr,
      fun hr3 ↦ khoslaQuadricExpectedDim_eq_two_iff hr3⟩
    rw [hrk_eq, khoslaQuadricExpectedDim_def]
    have hcast : ((2 * khoslaDegree r s + 1 - khoslaGenus r s : ℕ) : ℤ) =
        2 * (khoslaDegree r s : ℤ) + 1 - (khoslaGenus r s : ℤ) := by omega
    rw [hcast]
  · obtain ⟨C, D, hgen, hdeg, hdimD, hdim2D, hrk⟩ :=
      khoslaFarkas_maximalQuadricRank k (r := 4) (s := 2) (by decide) (by decide)
    have hgen10 : C.toScheme.genus k = 10 := by simpa [khoslaGenus_def] using hgen
    have hdeg12 : TauCeti.Divisor.degree D = 12 := by simpa [khoslaDegree_def] using hdeg
    have hdim15 : TauCeti.Divisor.dim (D + D) = 15 := by
      simpa [khoslaDegree_def, khoslaGenus_def] using hdim2D
    have hrk15 : Module.finrank k
        (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) = 15 := by
      have hmin : min ((4 + 2).choose 2) (2 * khoslaDegree 4 2 + 1 - khoslaGenus 4 2) = 15 := by
        decide
      rwa [hmin] at hrk
    let _ := TauCeti.finiteDimensional_riemannRochSpace (Curves.isFunctionField C) (D + D)
    have hsurj : Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D) := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [hrk15, ← hdim15, TauCeti.Divisor.dim_def])
    exact ⟨C, D, hgen10, hdeg12, hdimD, hdim15, hsurj, hrk15⟩
  · obtain ⟨C, D, hgen, hdeg, hdimD, hdim2D, hrk⟩ :=
      khoslaFarkas_maximalQuadricRank k hr (by omega : 1 ≤ r)
    have hg : khoslaGenus r r = r * (r + 1) := by rw [khoslaGenus_def]; ring
    have hd : khoslaDegree r r = r * (r + 1) := by rw [khoslaDegree_def]; ring
    have h2dg : 2 * khoslaDegree r r + 1 - khoslaGenus r r = r * (r + 1) + 1 := by
      rw [hg, hd]; omega
    have hlt : (r + 2).choose 2 < r * (r + 1) + 1 := by
      have h2 : 2 * (r + 2).choose 2 = (r + 2) * (r + 1) := by
        rw [Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega]
        exact Nat.mul_div_cancel'
          (by rw [mul_comm]; exact (Nat.even_mul_succ_self (r + 1)).two_dvd)
      have hmul : (r + 2) * (r + 1) < 2 * (r * (r + 1) + 1) := by nlinarith
      omega
    have hrk_eq : Module.finrank k
        (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) = (r + 2).choose 2 := by
      rw [h2dg, min_eq_left hlt.le] at hrk; exact hrk
    have hdim2D' : TauCeti.Divisor.dim (D + D) = r * (r + 1) + 1 := hdim2D.trans h2dg
    have hnsurj : ¬ Function.Surjective (TauCeti.Divisor.riemannRochMulLinearMap D D) := by
      intro hsurj
      have htop : Module.finrank k
          (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
          TauCeti.Divisor.dim (D + D) := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, TauCeti.Divisor.dim_def]
      omega
    exact ⟨C, D, hgen.trans hg, by rwa [hd] at hdeg, hdimD, hdim2D', hrk_eq, hnsurj⟩

/-! #### Base cases and sharpness counterexamples (under standard Lean axioms) -/

/-- **Base case (genus-$0$ Veronese polynomial multiplication, under standard Lean axioms)**: for
any field `k` and $r \in \mathbb{N}$ ($s = 0$, $g = 0$, $d = r$), multiplication on
`Polynomial.degreeLT k (r + 1)` surjects onto `Polynomial.degreeLT k (2 * r + 1)` with exact rank
`min ((r + 2).choose 2) (2 * khoslaDegree r 0 + 1 - khoslaGenus r 0)`. -/
theorem finrank_range_polyMul_degreeLT (k : Type u) [Field k] (r : ℕ) :
    let μ : (Polynomial.degreeLT k (r + 1) ⊗[k] Polynomial.degreeLT k (r + 1)) →ₗ[k]
        Polynomial.degreeLT k (2 * r + 1) :=
      TensorProduct.lift <| LinearMap.mk₂ k
        (fun p q ↦ ⟨p.1 * q.1, by
          rw [Polynomial.mem_degreeLT]
          have hp := Polynomial.mem_degreeLT.mp p.2
          have hq := Polynomial.mem_degreeLT.mp q.2
          rcases eq_or_ne p.1 0 with hp0 | hp0
          · rw [hp0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · rcases eq_or_ne q.1 0 with hq0 | hq0
            · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree hp0] at hp
              rw [Polynomial.degree_eq_natDegree hq0] at hq
              rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hp0,
                Polynomial.degree_eq_natDegree hq0]
              have hp' : p.1.natDegree < r + 1 := WithBot.coe_lt_coe.mp hp
              have hq' : q.1.natDegree < r + 1 := WithBot.coe_lt_coe.mp hq
              exact_mod_cast (by omega : p.1.natDegree + q.1.natDegree < 2 * r + 1)⟩)
        (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
        (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
        (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
        (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))
    Function.Surjective μ ∧
      Module.finrank k (LinearMap.range μ) =
        min ((r + 2).choose 2) (2 * khoslaDegree r 0 + 1 - khoslaGenus r 0) := by
  intro μ
  have hsurj : Function.Surjective μ := fun w ↦ by
    rw [← LinearMap.mem_range]
    have hspan : ∀ (m : ℕ) (hm : m < 2 * r + 1),
        (⟨Polynomial.X ^ m, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
          exact_mod_cast hm⟩ : Polynomial.degreeLT k (2 * r + 1)) ∈ LinearMap.range μ := by
      intro m hm
      let a := min m r; let b := m - a
      refine ⟨⟨Polynomial.X ^ a, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
          exact_mod_cast (by omega : a < r + 1)⟩ ⊗ₜ[k]
        ⟨Polynomial.X ^ b, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
          exact_mod_cast (by omega : b < r + 1)⟩, ?_⟩
      ext; simp [μ, ← pow_add, show a + b = m by omega]
    by_cases hw0 : w.1 = 0
    · have : w = 0 := Subtype.ext hw0
      rw [this]; exact Submodule.zero_mem _
    · have hlt : w.1.natDegree < 2 * r + 1 := by
        have hdeg := Polynomial.mem_degreeLT.mp w.2
        rw [Polynomial.degree_eq_natDegree hw0] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
      have hdecomp : w = ∑ i : Fin (2 * r + 1), w.1.coeff i.val •
          (⟨Polynomial.X ^ i.val, by
            rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
            exact_mod_cast i.isLt⟩ : Polynomial.degreeLT k (2 * r + 1)) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul, Polynomial.smul_eq_C_mul]
        rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ Polynomial.C (w.1.coeff j) * Polynomial.X ^ j)]
        exact Polynomial.as_sum_range_C_mul_X_pow' w.1 hlt
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hspan i.val i.isLt)
  refine ⟨hsurj, ?_⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis k (2 * r + 1)), Fintype.card_fin]
  have hle : 2 * r + 1 ≤ (r + 2).choose 2 := by
    have h2 : 2 * (r + 2).choose 2 = (r + 2) * (r + 1) := by
      rw [Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega]
      exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (r + 1)).two_dvd)
    have h3 : 2 * (2 * r + 1) ≤ (r + 2) * (r + 1) :=
      calc 2 * (2 * r + 1) = 4 * r + 2 := by ring
        _ ≤ r * r + 3 * r + 2 := by nlinarith
        _ = (r + 2) * (r + 1) := by ring
    omega
  simp [khoslaDegree_def, khoslaGenus_def, min_eq_right hle]

private lemma finrank_range_riemannRochMulLinearMap_zero_pos {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    0 < Module.finrank k
      (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap (0 : TauCeti.Divisor k F) 0)) := by
  let _ := TauCeti.finiteDimensional_riemannRochSpace hF (0 + 0 : TauCeti.Divisor k F)
  have h1mem : (1 : F) ∈ TauCeti.riemannRochSpace (0 : TauCeti.Divisor k F) := by
    rw [TauCeti.riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex]; exact ⟨1, by simp⟩
  let z : TauCeti.riemannRochSpace (0 : TauCeti.Divisor k F) ⊗[k]
      TauCeti.riemannRochSpace (0 : TauCeti.Divisor k F) := ⟨1, h1mem⟩ ⊗ₜ[k] ⟨1, h1mem⟩
  have hz : TauCeti.Divisor.riemannRochMulLinearMap (0 : TauCeti.Divisor k F) 0 z ≠ 0 := fun h ↦ by
    have hval := congrArg Subtype.val h; simp [z] at hval
  have hne : LinearMap.range
      (TauCeti.Divisor.riemannRochMulLinearMap (0 : TauCeti.Divisor k F) 0) ≠ ⊥ := fun hbot ↦ by
    have hmem : TauCeti.Divisor.riemannRochMulLinearMap (0 : TauCeti.Divisor k F) 0 z ∈
        (⊥ : Submodule k _) := hbot ▸ LinearMap.mem_range_self _ z
    exact hz (by simpa using hmem)
  exact (Module.finrank_pos_iff (R := k)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)

/-- **Base case (trivial divisor on `ℙ¹_k`, under standard Lean axioms)**: on `projectiveLineCurve
k` ($g = 0$), $D = 0$ achieves maximal multiplication rank
`1 = min ((0 + 2).choose 2) (2 * 0 + 1 - 0)`. -/
theorem projectiveLineCurve_maximalRank_zero (k : Type u) [Field k] :
    let C := Curves.projectiveLineCurve k
    let D : TauCeti.Divisor k C.toScheme.functionField := 0
    C.toScheme.genus k = khoslaGenus 0 0 ∧
      TauCeti.Divisor.degree D = (khoslaDegree 0 0 : ℤ) ∧
      TauCeti.Divisor.dim D = 1 ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((0 + 2).choose 2) (2 * khoslaDegree 0 0 + 1 - khoslaGenus 0 0) := by
  intro C D
  have hF := Curves.isFunctionField C
  have hex := Curves.isIntegrallyClosedIn_projectiveLineCurve (k := k)
  have hdim0 : TauCeti.Divisor.dim D = 1 := TauCeti.Divisor.dim_zero_of_isIntegrallyClosedIn hF hex
  have hpos := finrank_range_riemannRochMulLinearMap_zero_pos hF hex
  have hle : Module.finrank k
      (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) ≤ 1 := by
    have h := finrank_range_riemannRochMulLinearMap_self_le hF D (r := 0) hdim0
    have hdim00 : TauCeti.Divisor.dim (D + D) = 1 := by rw [add_zero]; exact hdim0
    exact h.trans ((min_le_right _ _).trans_eq hdim00)
  refine ⟨Curves.genus_projectiveLineCurve, by simp [D], hdim0, ?_⟩
  have heq : Module.finrank k
      (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) = 1 := by
    dsimp only [D] at hle ⊢; omega
  rw [heq]; decide

/-- **Sharpness counterexample (dropping $2 \le r$ on `kleinQuarticCurveRat`, under standard Lean
axioms)**: at $r = 0$, $s = 3$ ($g = 3$, $d = 0$), `kleinQuarticCurveRat` with $D = 0$ has
multiplication rank `1`, strictly exceeding `min ((0 + 2).choose 2) (2 * 0 + 1 - 3) = 0`. -/
theorem not_maximalRank_formula_at_r_zero_kleinQuartic :
    let C := Curves.kleinQuarticCurveRat
    let D : TauCeti.Divisor ℚ C.toScheme.functionField := 0
    C.toScheme.genus ℚ = khoslaGenus 0 3 ∧
      TauCeti.Divisor.degree D = (khoslaDegree 0 3 : ℤ) ∧
      TauCeti.Divisor.dim D = 0 + 1 ∧
      Module.finrank ℚ (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) ≠
        min ((0 + 2).choose 2) (2 * khoslaDegree 0 3 + 1 - khoslaGenus 0 3) := by
  intro C D
  have hF := Curves.isFunctionField C
  have hex := Curves.isIntegrallyClosedIn_kleinQuarticCurveRat
  have hdim0 : TauCeti.Divisor.dim D = 1 := TauCeti.Divisor.dim_zero_of_isIntegrallyClosedIn hF hex
  have hpos := finrank_range_riemannRochMulLinearMap_zero_pos hF hex
  refine ⟨Curves.genus_kleinQuarticCurveRat, by simp [D], hdim0, ?_⟩
  have hrhs : min ((0 + 2).choose 2) (2 * khoslaDegree 0 3 + 1 - khoslaGenus 0 3) = 0 := by decide
  rw [hrhs]; dsimp only [D]; omega

end KhoslaFarkasMaximalRankPillar

end PaperLib.AlgebraicGeometry.Moduli
