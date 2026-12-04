module

public import PaperLib.AlgebraicGeometry.Moduli.CurveModuliDivisor.ConeAlgebra
public import PaperLib.AlgebraicGeometry.Moduli.CurveModuliDivisor.KhoslaFarkas
public import PaperLib.Meta.Megatheorem

/-!
# Curve Moduli Divisors, Maximal Quadric Rank, Severi Varieties, and Hurwitz Covers

Canonical algebraic-geometric megatheorem on Severi varieties of nodal plane curves and Hurwitz
covers (`PaperLib.AlgebraicGeometry.Moduli.harris_severi_and_clebschHurwitz_irreducibility`),
together with its `@[megatheorem_corollary]` consequences, base cases and sharpness counterexamples
under standard Lean axioms, and re-exports of the Cornalba--Harris cone algebra
(`CurveModuliDivisor.ConeAlgebra`) and Khosla--Farkas maximal quadric rank theorem
(`CurveModuliDivisor.KhoslaFarkas`):

1. **Cone algebra, Severi, and Hurwitz foundations (under standard Lean axioms)**
   (`CurveModuliDivisor.ConeAlgebra`):
   Cornalba--Harris elliptic-tail intersection `ellipticTailDeg`, canonical Severi nodal plane
   curve forms and vanishing ideal (`ternaryMonomial`, `ternaryForm`, `projectiveSingularLocus`,
   `IsNodalPlaneCurveForm`, `severiFormSet`, `severiIdeal`), Hurwitz transposition monodromy
   (`IsHurwitzMonodromy`, `hurwitzMove`, `HurwitzEquiv`), parameterized cone consequences on
   `CurveModuliPicQ g`, and Castelnuovo-scaled Khosla--Farkas slope elimination.
2. **Khosla--Farkas maximal quadric rank (under standard Lean axioms)**
   (`CurveModuliDivisor.KhoslaFarkas`):
   symmetric quadratic multiplication rank upper bound
   `finrank_range_riemannRochMulLinearMap_self_le`, maximal quadric rank on
   `RegularProperCurveCat k` at $\rho(g, r, d) = 0$ (`khoslaFarkas_maximalQuadricRank`),
   `khoslaFarkas_quadricRank_corollaries`, Veronese and $\mathbb{P}^1$ base cases, and
   Klein-quartic sharpness at $r = 0$.
3. **Harris's Severi and Clebsch--Hurwitz irreducibility pillar**
   (`PaperLib.AlgebraicGeometry.Moduli.harris_severi_and_clebschHurwitz_irreducibility`):
   Harris's Severi irreducibility and affine-cone Krull dimension `3 * d + g` of
   `severiIdeal k d g` ($d \ge 3$, $g \le \binom{d - 1}{2}$) and Clebsch--Hurwitz braid
   transitivity and simply branched Hurwitz cover realization on `RegularProperCurveCat k`
   ($n \ge 2$), with bundled `@[megatheorem_corollary]` consequences
   `harris_severi_and_clebschHurwitz_corollaries`, base cases under standard Lean axioms
   (`exists_isHurwitzMonodromy`, `clebschHurwitz_transitivity_deg_two`,
   `severi_lines_irreducible_and_dim`), and sharpness counterexamples.

## Main results

* `PaperLib.AlgebraicGeometry.Moduli.harris_severi_and_clebschHurwitz_irreducibility`,
  `PaperLib.AlgebraicGeometry.Moduli.harris_severi_and_clebschHurwitz_corollaries`: Severi
  irreducibility and Clebsch--Hurwitz irreducibility and Riemann existence pillar and bundled
  corollaries.
* `PaperLib.AlgebraicGeometry.Moduli.exists_isHurwitzMonodromy`,
  `PaperLib.AlgebraicGeometry.Moduli.clebschHurwitz_transitivity_deg_two`,
  `PaperLib.AlgebraicGeometry.Moduli.severi_lines_irreducible_and_dim`: unconditional base cases
  under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.Moduli.not_isPrime_severiIdeal_of_genus_gt`,
  `PaperLib.AlgebraicGeometry.Moduli.not_isPrime_severiIdeal_zero`,
  `PaperLib.AlgebraicGeometry.Moduli.not_isHurwitzMonodromy_deg_one_and_odd`: unconditional
  sharpness counterexamples under standard Lean axioms.

## References

* J. Harris, *On the Severi problem*, Invent. Math. **84** (1986), no. 3, 445--461,
  DOI `10.1007/bf01388741`.
* A. Clebsch, *Zur Theorie der Riemann'schen Fläche*, Math. Ann. **6** (1873), 216--230,
  DOI `10.1007/bf01443193`.
* A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, Math. Ann. **39**
  (1891), 1--61, DOI `10.1007/bf01199469`.
* W. Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. (2)
  **90** (1969), no. 3, 542--575, DOI `10.2307/1970748`.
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

universe u

namespace PaperLib.AlgebraicGeometry.Moduli

open CategoryTheory PaperLib.AlgebraicGeometry.Curves
open scoped PaperLib.AlgebraicGeometry.Curves

/-! ### Harris's Severi and Clebsch--Hurwitz irreducibility -/

section HarrisSeveriClebschHurwitzPillar

/-- **Harris's Severi Irreducibility Theorem and the Clebsch--Hurwitz Theorem**
(J. Harris, *On the Severi problem*, Invent. Math. **84** (1986), no. 3, 445--461,
DOI `10.1007/bf01388741`; A. Clebsch, *Zur Theorie der Riemann'schen Fläche*, Math. Ann. **6**
(1873), 216--230, DOI `10.1007/bf01443193`; A. Hurwitz, *Ueber Riemann'sche Flächen mit
gegebenen Verzweigungspunkten*, Math. Ann. **39** (1891), 1--61, DOI `10.1007/bf01199469`;
W. Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. (2)
**90** (1969), no. 3, 542--575, DOI `10.2307/1970748`): over any algebraically closed field `k` of
characteristic zero:
1. *(Harris's Severi irreducibility)* for $d \ge 3$ and $0 \le g \le \binom{d - 1}{2}$,
   `severiFormSet k d g` is nonempty, `severiIdeal k d g` is prime, and
   `MvPolynomial (Sym (Fin 3) d) k ⧸ severiIdeal k d g` has Krull dimension `3 * d + g`;
2. *(Clebsch--Hurwitz irreducibility & Riemann existence)* for $n \ge 2$ and $g \in \mathbb{N}$,
   any two families in `IsHurwitzMonodromy n (2 * g + 2 * n - 2)` are `HurwitzEquiv`, and there
   exists a simply branched degree-`n` morphism `f : C ⟶ projectiveLineCurve k` from a regular
   proper curve `C` of genus `g`. -/
megatheorem harris_severi_and_clebschHurwitz_irreducibility
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    (∀ d g : ℕ, 3 ≤ d → g ≤ (d - 1).choose 2 →
      (severiFormSet k d g).Nonempty ∧ (severiIdeal k d g).IsPrime ∧
      ringKrullDim (MvPolynomial (Sym (Fin 3) d) k ⧸ severiIdeal k d g) =
        ((3 * d + g : ℕ) : WithBot ℕ∞)) ∧
    (∀ n g : ℕ, 2 ≤ n →
      (∀ τ₁ τ₂ : Fin (2 * g + 2 * n - 2) → Equiv.Perm (Fin n),
        IsHurwitzMonodromy n (2 * g + 2 * n - 2) τ₁ →
        IsHurwitzMonodromy n (2 * g + 2 * n - 2) τ₂ →
        HurwitzEquiv n (2 * g + 2 * n - 2) τ₁ τ₂) ∧
      (∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
          (f : C ⟶ Curves.projectiveLineCurve k),
        C.toScheme.genus k = g ∧ Curves.Hom.degree f = n ∧
        ∀ x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme,
          (Curves.Hom.ramificationDivisor f (Curves.Hom.IsSeparable.of_charZero f)).coeff
            x ≤ 1))

private lemma three_mul_add_choose_eq_choose (d : ℕ) (hd : 1 ≤ d) :
    3 * d + (d - 1).choose 2 = (d + 2).choose 2 := by
  have htwo : ∀ m : ℕ, 2 * (m + 1).choose 2 = (m + 1) * m := fun m ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
  rcases d with _ | _ | m
  · omega
  · decide
  · rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 2 = (m + 3) + 1 by omega]
    have h1 := htwo m
    have h2 := htwo (m + 3)
    have : 2 * (3 * (m + 2) + (m + 1).choose 2) = 2 * ((m + 3) + 1).choose 2 := by linarith
    omega

private lemma isIntegrallyClosedIn_of_isAlgClosed {k F : Type u} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] : IsIntegrallyClosedIn k F :=
  ⟨(algebraMap k F).injective, fun {x} ↦
    ⟨fun hx ↦ minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx)),
     fun ⟨_, ha⟩ ↦ ha ▸ isIntegral_algebraMap⟩⟩

/-! #### Base cases and sharpness counterexamples (under standard Lean axioms) -/

private lemma prod_ofFn_paired_swaps {n b : ℕ} (τ : Fin b → Equiv.Perm (Fin n))
    (hswap : ∀ i : Fin b, (τ i).IsSwap)
    (hpair : ∀ (j : ℕ) (hj : 2 * j + 1 < b), τ ⟨2 * j, by omega⟩ = τ ⟨2 * j + 1, hj⟩)
    (m : ℕ) (hm : 2 * m ≤ b) :
    (List.ofFn (fun i : Fin (2 * m) ↦ τ ⟨i.val, by omega⟩)).prod = 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    have h1 : (List.ofFn (fun i : Fin (2 * (r + 1)) ↦ τ ⟨i.val, by omega⟩)) =
        (List.ofFn (fun i : Fin (2 * r) ↦ τ ⟨i.val, by omega⟩)) ++
          [τ ⟨2 * r, by omega⟩, τ ⟨2 * r + 1, by omega⟩] := by
      refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
      simp only [List.getElem_ofFn]
      by_cases hlt : idx < 2 * r
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using (not_lt.mp hlt))]
        have hcases : idx - 2 * r = 0 ∨ idx - 2 * r = 1 := by simp at hlt1; omega
        rcases hcases with h0 | h1
        · simp only [List.length_ofFn, h0, List.getElem_cons_zero]
          exact congrArg τ (Fin.ext (by dsimp only; omega))
        · simp only [List.length_ofFn, h1, List.getElem_cons_succ, List.getElem_cons_zero]
          exact congrArg τ (Fin.ext (by dsimp only; omega))
    rw [h1, List.prod_append, ih (by omega), one_mul, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, ← hpair r (by omega)]
    rcases hswap ⟨2 * r, by omega⟩ with ⟨x, y, _, hxy⟩
    rw [hxy, Equiv.swap_mul_self]

/-- **Base case (general Hurwitz monodromy nonemptiness, under standard Lean axioms)**: for every
$n \ge 2$ and $g \in \mathbb{N}$, `IsHurwitzMonodromy n (2 * g + 2 * n - 2)` is nonempty. -/
theorem exists_isHurwitzMonodromy {n g : ℕ} (hn : 2 ≤ n) :
    ∃ τ : Fin (2 * g + 2 * n - 2) → Equiv.Perm (Fin n),
      IsHurwitzMonodromy n (2 * g + 2 * n - 2) τ := by
  let b := 2 * g + 2 * n - 2
  let adj : ℕ → Equiv.Perm (Fin n) := fun t ↦
    if ht : t + 1 < n then Equiv.swap ⟨t, by omega⟩ ⟨t + 1, ht⟩
    else Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩
  let τ : Fin b → Equiv.Perm (Fin n) := fun j ↦
    if j.val < 2 * g + 2 then Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩
    else adj ((j.val - (2 * g + 2)) / 2 + 1)
  have hpair : ∀ (j : ℕ) (hj : 2 * j + 1 < b), τ ⟨2 * j, by omega⟩ = τ ⟨2 * j + 1, hj⟩ := by
    intro j hj; dsimp only [τ]
    by_cases hlt : 2 * j < 2 * g + 2
    · have hlt' : 2 * j + 1 < 2 * g + 2 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ 2 * j + 1 < 2 * g + 2 := by omega
      simp only [hlt, hlt', ↓reduceIte]; congr 2; omega
  have hswap : ∀ i : Fin b, (τ i).IsSwap := fun i ↦ by
    dsimp only [τ, adj]; split_ifs <;> exact Equiv.Perm.swap_isSwap_iff.mpr (by simp [Fin.ext_iff])
  have hprod : (List.ofFn τ).prod = 1 := by
    have hm : b = 2 * (g + n - 1) := by omega
    have hEqList : List.ofFn τ =
        List.ofFn (fun i : Fin (2 * (g + n - 1)) ↦ τ ⟨i.val, by omega⟩) :=
      List.ext_getElem (by simp [hm]) fun i _ _ ↦ by simp
    rw [hEqList]
    exact prod_ofFn_paired_swaps τ hswap hpair (g + n - 1) (by omega)
  have htrans : MulAction.IsPretransitive (Subgroup.closure (Set.range τ)) (Fin n) := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ (z : Fin n),
        ∃ σ : Subgroup.closure (Set.range τ), (σ : Equiv.Perm (Fin n)) ⟨0, by omega⟩ = z := by
      intro ⟨z, hz⟩
      induction z with
      | zero => exact ⟨1, rfl⟩
      | succ t ih =>
        obtain ⟨σ, hσ⟩ := ih (by omega)
        have hmem : Equiv.swap ⟨t, by omega⟩ ⟨t + 1, hz⟩ ∈ Subgroup.closure (Set.range τ) := by
          apply Subgroup.subset_closure
          by_cases ht0 : t = 0
          · subst ht0; refine ⟨⟨0, by omega⟩, ?_⟩; simp [τ]
          · refine ⟨⟨2 * g + 2 + 2 * (t - 1), by omega⟩, ?_⟩
            dsimp only [τ, adj]
            have hnot : ¬ (2 * g + 2 + 2 * (t - 1) < 2 * g + 2) := by omega
            have hidx : (2 * g + 2 + 2 * (t - 1) - (2 * g + 2)) / 2 + 1 = t := by omega
            simp only [hnot, ↓reduceIte, hidx, hz, ↓reduceDIte]
        refine ⟨⟨Equiv.swap ⟨t, by omega⟩ ⟨t + 1, hz⟩, hmem⟩ * σ, ?_⟩
        change Equiv.swap ⟨t, by omega⟩ ⟨t + 1, hz⟩ ((σ : Equiv.Perm (Fin n)) ⟨0, by omega⟩) = _
        rw [hσ, Equiv.swap_apply_left]
    obtain ⟨σ₁, hσ₁⟩ := hreach0 x
    obtain ⟨σ₂, hσ₂⟩ := hreach0 y
    refine ⟨σ₂ * σ₁⁻¹, ?_⟩
    change (σ₂ : Equiv.Perm (Fin n)) ((σ₁ : Equiv.Perm (Fin n))⁻¹ x) = y
    rw [← hσ₁]; simp [hσ₂]
  exact ⟨τ, isHurwitzMonodromy_iff.mpr ⟨hswap, hprod, htrans⟩⟩

/-- **Harris's Severi domain/codimension/nodal-cubic and Clebsch--Hurwitz cover/orbit
corollaries**: over any algebraically closed field `k` of characteristic zero:
1. *(Severi coordinate ring)* for $d \ge 3$ and $g \le \binom{d - 1}{2}$,
   `MvPolynomial (Sym (Fin 3) d) k ⧸ severiIdeal k d g` is an integral domain of Krull dimension
   `3 * d + g` with codimension identity `3 * d + g + ((d - 1).choose 2 - g) = (d + 2).choose 2`;
2. *(Nodal plane cubics, $d = 3, g = 0$)* `severiFormSet k 3 0` is nonempty, `severiIdeal k 3 0`
   is prime, and the quotient has Krull dimension `9`;
3. *(Simply branched Hurwitz cover with exact Riemann--Hurwitz branch count)* for $n \ge 2$ and
   $g \in \mathbb{N}$, there exists a simply branched degree-`n` morphism
   `f : C ⟶ projectiveLineCurve k` from a genus-`g` curve with total ramification degree
   `2 * g + 2 * n - 2`;
4. *(Single Hurwitz braid orbit)* for $n \ge 2$ and $g \in \mathbb{N}$, there exists a base
   monodromy tuple `τ₀` in `IsHurwitzMonodromy n (2 * g + 2 * n - 2)` to which every other tuple
   is `HurwitzEquiv`. -/
@[megatheorem_corollary]
theorem harris_severi_and_clebschHurwitz_corollaries
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    (∀ {d g : ℕ}, 3 ≤ d → g ≤ (d - 1).choose 2 →
      IsDomain (MvPolynomial (Sym (Fin 3) d) k ⧸ severiIdeal k d g) ∧
        ringKrullDim (MvPolynomial (Sym (Fin 3) d) k ⧸ severiIdeal k d g) =
          ((3 * d + g : ℕ) : WithBot ℕ∞) ∧
        3 * d + g + ((d - 1).choose 2 - g) = (d + 2).choose 2) ∧
    ((severiFormSet k 3 0).Nonempty ∧ (severiIdeal k 3 0).IsPrime ∧
      ringKrullDim (MvPolynomial (Sym (Fin 3) 3) k ⧸ severiIdeal k 3 0) = (9 : WithBot ℕ∞)) ∧
    (∀ {n g : ℕ}, 2 ≤ n →
      ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
          (f : C ⟶ Curves.projectiveLineCurve k),
        C.toScheme.genus k = g ∧ Curves.Hom.degree f = n ∧
        (∀ x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme,
          (Curves.Hom.ramificationDivisor f (Curves.Hom.IsSeparable.of_charZero f)).coeff
            x ≤ 1) ∧
        TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree
          (C.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
          (Curves.Hom.ramificationDivisor f (Curves.Hom.IsSeparable.of_charZero f)) =
          (2 * (g : ℤ) + 2 * (n : ℤ) - 2)) ∧
    (∀ {n g : ℕ}, 2 ≤ n →
      ∃ τ₀ : Fin (2 * g + 2 * n - 2) → Equiv.Perm (Fin n),
        IsHurwitzMonodromy n (2 * g + 2 * n - 2) τ₀ ∧
        ∀ τ : Fin (2 * g + 2 * n - 2) → Equiv.Perm (Fin n),
          IsHurwitzMonodromy n (2 * g + 2 * n - 2) τ →
          HurwitzEquiv n (2 * g + 2 * n - 2) τ τ₀) := by
  have hHS := harris_severi_and_clebschHurwitz_irreducibility k
  refine ⟨fun {d g} hd hg ↦ ?_, by simpa using hHS.1 3 0 (by decide) (by decide),
    fun {n g} hn ↦ ?_, fun {n g} hn ↦ ?_⟩
  · obtain ⟨_, hprime, hdim⟩ := hHS.1 d g hd hg
    have : (severiIdeal k d g).IsPrime := hprime
    refine ⟨Ideal.Quotient.isDomain (severiIdeal k d g), hdim, ?_⟩
    have htot := three_mul_add_choose_eq_choose d (by omega); omega
  · obtain ⟨C, f, hgen, hdeg, hsimp⟩ := (hHS.2 n g hn).2
    have hrh := Curves.Hom.riemann_hurwitz f
      isIntegrallyClosedIn_of_isAlgClosed
      Curves.isIntegrallyClosedIn_projectiveLineCurve
      (Curves.Hom.IsSeparable.of_charZero f)
    rw [hgen, hdeg, Curves.genus_projectiveLineCurve] at hrh
    simp only [Nat.cast_zero, mul_zero, zero_sub] at hrh
    exact ⟨C, f, hgen, hdeg, hsimp, by linarith⟩
  · obtain ⟨τ₀, hτ₀⟩ := exists_isHurwitzMonodromy (n := n) (g := g) hn
    exact ⟨τ₀, hτ₀, fun τ hτ ↦ (hHS.2 n g hn).1 τ τ₀ hτ hτ₀⟩

/-- **Base case (Clebsch--Hurwitz transitivity in degree $n = 2$, hyperelliptic covers, under
standard Lean axioms)**: for every $g \in \mathbb{N}$, `IsHurwitzMonodromy 2 (2 * g + 2)` is a
singleton and `HurwitzEquiv` is transitive on it. -/
theorem clebschHurwitz_transitivity_deg_two (g : ℕ) :
    (∃ τ : Fin (2 * g + 2) → Equiv.Perm (Fin 2), IsHurwitzMonodromy 2 (2 * g + 2) τ) ∧
      ∀ τ₁ τ₂ : Fin (2 * g + 2) → Equiv.Perm (Fin 2),
        IsHurwitzMonodromy 2 (2 * g + 2) τ₁ → IsHurwitzMonodromy 2 (2 * g + 2) τ₂ →
        HurwitzEquiv 2 (2 * g + 2) τ₁ τ₂ := by
  have hswap_unique : ∀ σ : Equiv.Perm (Fin 2), σ.IsSwap → σ = Equiv.swap 0 1 := by
    intro σ ⟨x, y, hxy, hσ⟩
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact hσ
    · simpa [Equiv.swap_comm] using hσ
    · exact absurd rfl hxy
  have hlen : 2 * g + 2 * 2 - 2 = 2 * g + 2 := by omega
  have hex : ∃ τ : Fin (2 * g + 2) → Equiv.Perm (Fin 2), IsHurwitzMonodromy 2 (2 * g + 2) τ :=
    hlen ▸ exists_isHurwitzMonodromy (n := 2) (g := g) le_rfl
  refine ⟨hex, fun τ₁ τ₂ h₁ h₂ ↦ ?_⟩
  have heq : τ₁ = τ₂ := funext fun i ↦
    (hswap_unique _ ((isHurwitzMonodromy_iff.mp h₁).1 i)).trans
      (hswap_unique _ ((isHurwitzMonodromy_iff.mp h₂).1 i)).symm
  rw [heq]; exact hurwitzEquiv_refl τ₂

private lemma ternaryForm_one_eq {k : Type u} [CommRing k] (c : Sym (Fin 3) 1 → k) :
    ternaryForm 1 c =
      MvPolynomial.C (c (Sym.replicate 1 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (c (Sym.replicate 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (c (Sym.replicate 1 2)) * MvPolynomial.X 2 := by
  rw [ternaryForm_def]
  have huniv : (Finset.univ : Finset (Sym (Fin 3) 1)) =
      {Sym.replicate 1 0, Sym.replicate 1 1, Sym.replicate 1 2} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp m.2
    have hm : m = Sym.replicate 1 a := Subtype.ext (by simpa [Sym.replicate] using ha)
    fin_cases a <;> simp [hm]
  have hmon : ∀ j : Fin 3, ternaryMonomial k (Sym.replicate 1 j) = MvPolynomial.X j := fun j ↦ by
    rw [ternaryMonomial_def]; simp [Sym.replicate]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hmon 0, hmon 1, hmon 2, add_assoc]

private lemma pderiv_ternaryForm_one {k : Type u} [CommRing k] (c : Sym (Fin 3) 1 → k)
    (j : Fin 3) :
    MvPolynomial.pderiv j (ternaryForm 1 c) = MvPolynomial.C (c (Sym.replicate 1 j)) := by
  rw [ternaryForm_one_eq]; fin_cases j <;> simp [map_add, MvPolynomial.pderiv_X]

private lemma irreducible_ternaryForm_one_of_ne_zero {k : Type u} [Field k]
    {c : Sym (Fin 3) 1 → k} (hc : c ≠ 0) :
    Irreducible (ternaryForm 1 c) := by
  have hne : ternaryForm 1 c ≠ 0 := by
    intro h0; apply hc; funext m
    obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp m.2
    have hm : m = Sym.replicate 1 j := Subtype.ext (by simpa [Sym.replicate] using hj)
    have hpd := congrArg (MvPolynomial.pderiv j) h0
    rw [pderiv_ternaryForm_one, map_zero, ← MvPolynomial.C_0] at hpd
    rw [hm]; exact MvPolynomial.C_injective (Fin 3) k hpd
  have htd : (ternaryForm 1 c).totalDegree = 1 := (isHomogeneous_ternaryForm 1 c).totalDegree hne
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 : (ternaryForm 1 c).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
    have hadd : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, htd]
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · left
      have haC : a = MvPolynomial.C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
      rw [haC]
      exact RingHom.isUnit_map MvPolynomial.C (isUnit_iff_ne_zero.mpr fun h0 ↦
        ha0 (by rw [haC, h0, map_zero]))
    · right
      have hbC : b = MvPolynomial.C (b.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
      rw [hbC]
      exact RingHom.isUnit_map MvPolynomial.C (isUnit_iff_ne_zero.mpr fun h0 ↦
        hb0 (by rw [hbC, h0, map_zero]))

/-- **Base case (Severi variety of projective lines, $d = 1$, $g = 0$, under standard Lean
axioms)**: over any field `k` of characteristic zero, `severiFormSet k 1 0 = {c | c ≠ 0}`,
`severiIdeal k 1 0 = ⊥` is prime, and the affine-cone coordinate ring has Krull dimension
`3 = 3 * 1 + 0`. -/
theorem severi_lines_irreducible_and_dim (k : Type u) [Field k] [CharZero k] :
    severiFormSet k 1 0 = {c | c ≠ 0} ∧ (severiFormSet k 1 0).Nonempty ∧
      severiIdeal k 1 0 = ⊥ ∧ (severiIdeal k 1 0).IsPrime ∧
      ringKrullDim (MvPolynomial (Sym (Fin 3) 1) k ⧸ severiIdeal k 1 0) =
        ((3 * 1 + 0 : ℕ) : WithBot ℕ∞) := by
  have hset : severiFormSet k 1 0 = {c | c ≠ 0} := by
    ext c; simp only [mem_severiFormSet_iff, isNodalPlaneCurveForm_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hirr, _⟩, _, _⟩ rfl
      exact hirr.ne_zero (by simp [ternaryForm_def])
    · intro hc
      have hnosig : ∀ p : Fin 3 → k,
          ¬ (∀ j : Fin 3, MvPolynomial.aeval p (MvPolynomial.pderiv j (ternaryForm 1 c)) = 0) := by
        intro p hp; apply hc; funext m
        obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp m.2
        have hm : m = Sym.replicate 1 j := Subtype.ext (by simpa [Sym.replicate] using hj)
        have hj' := hp j
        rw [pderiv_ternaryForm_one, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply] at hj'
        rw [hm]; exact hj'
      have hempty : projectiveSingularLocus (ternaryForm 1 c) = ∅ := by
        ext q; simp only [mem_projectiveSingularLocus_iff, Set.mem_empty_iff_false, iff_false]
        intro hq; exact hnosig q.rep (hq q.rep q.rep_ne_zero (Projectivization.mk_rep q)).2
      refine ⟨⟨isHomogeneous_ternaryForm 1 c, irreducible_ternaryForm_one_of_ne_zero hc,
          fun p _ _ hgrad ↦ absurd hgrad (hnosig p)⟩, hempty ▸ Set.finite_empty, by simp [hempty]⟩
  have hne : (severiFormSet k 1 0).Nonempty := by
    rw [hset]; exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (Sym.replicate 1 0))⟩
  have hideal : severiIdeal k 1 0 = ⊥ := by
    refine le_antisymm (fun P hP ↦ ?_) bot_le
    rw [mem_severiIdeal_iff, hset] at hP
    have hmul0 : MvPolynomial.X (Sym.replicate 1 (0 : Fin 3)) * P = 0 := by
      apply MvPolynomial.funext; intro c
      rw [map_zero, map_mul, MvPolynomial.eval_X]
      by_cases hc : c = 0
      · subst hc; simp
      · rw [hP c hc, mul_zero]
    rcases mul_eq_zero.mp hmul0 with hX | hP0
    · exact absurd hX (MvPolynomial.X_ne_zero _)
    · exact Ideal.mem_bot.mpr hP0
  have hprime : (severiIdeal k 1 0).IsPrime := by rw [hideal]; exact Ideal.isPrime_bot
  have hdim : ringKrullDim (MvPolynomial (Sym (Fin 3) 1) k ⧸ severiIdeal k 1 0) =
      ((3 * 1 + 0 : ℕ) : WithBot ℕ∞) := by
    rw [hideal, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq]
    norm_num
  exact ⟨hset, hne, hideal, hprime, hdim⟩

/-- **Sharpness counterexample (arithmetic genus bound $g \le \binom{d - 1}{2}$, under standard
Lean axioms)**: whenever $\binom{d - 1}{2} < g$, `severiFormSet k d g = ∅` and
`severiIdeal k d g = ⊤` is not prime. -/
theorem not_isPrime_severiIdeal_of_genus_gt (k : Type u) [Field k] {d g : ℕ}
    (hg : (d - 1).choose 2 < g) :
    severiFormSet k d g = ∅ ∧ severiIdeal k d g = ⊤ ∧ ¬ (severiIdeal k d g).IsPrime := by
  have hempty : severiFormSet k d g = ∅ := by
    ext c; simp only [mem_severiFormSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hcard⟩; omega
  have htop : severiIdeal k d g = ⊤ := by
    rw [Ideal.eq_top_iff_one, mem_severiIdeal_iff, hempty]; intro _ hc; exact False.elim hc
  exact ⟨hempty, htop, fun h ↦ (htop ▸ h).ne_top rfl⟩

/-- **Sharpness counterexample (degree $d = 0$, under standard Lean axioms)**: constant forms are
never irreducible, so `severiFormSet k 0 g = ∅` and `severiIdeal k 0 g = ⊤` is not prime. -/
theorem not_isPrime_severiIdeal_zero (k : Type u) [Field k] (g : ℕ) :
    severiFormSet k 0 g = ∅ ∧ severiIdeal k 0 g = ⊤ ∧ ¬ (severiIdeal k 0 g).IsPrime := by
  have hempty : severiFormSet k 0 g = ∅ := by
    ext c; simp only [mem_severiFormSet_iff, isNodalPlaneCurveForm_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hirr, _⟩, _, _⟩
    have hC : ternaryForm 0 c = MvPolynomial.C (c ∅) := by
      rw [ternaryForm_def]
      have huniv : (Finset.univ : Finset (Sym (Fin 3) 0)) = {∅} := by
        ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Multiset.card_eq_zero.mp m.2)
      rw [huniv, Finset.sum_singleton, ternaryMonomial_def]
      change MvPolynomial.C (c ∅) * (Multiset.map MvPolynomial.X 0).prod = MvPolynomial.C (c ∅)
      simp
    rw [hC] at hirr
    rcases eq_or_ne (c ∅) 0 with h0 | hne
    · exact hirr.ne_zero (by rw [h0, map_zero])
    · exact hirr.not_isUnit (RingHom.isUnit_map MvPolynomial.C (isUnit_iff_ne_zero.mpr hne))
  have htop : severiIdeal k 0 g = ⊤ := by
    rw [Ideal.eq_top_iff_one, mem_severiIdeal_iff, hempty]; intro _ hc; exact False.elim hc
  exact ⟨hempty, htop, fun h ↦ (htop ▸ h).ne_top rfl⟩

/-- **Sharpness counterexamples (Hurwitz degree $n = 1$ and odd branch count, under standard Lean
axioms)**: `IsHurwitzMonodromy 1 b τ` is empty for $b \ge 1$ and `IsHurwitzMonodromy n b τ` is empty
for odd $b$. -/
theorem not_isHurwitzMonodromy_deg_one_and_odd :
    (∀ (b : ℕ), 1 ≤ b → ∀ τ : Fin b → Equiv.Perm (Fin 1), ¬ IsHurwitzMonodromy 1 b τ) ∧
      (∀ (n b : ℕ), Odd b → ∀ τ : Fin b → Equiv.Perm (Fin n), ¬ IsHurwitzMonodromy n b τ) := by
  refine ⟨fun b hb τ hτ ↦ ?_, fun n b hb τ hτ ↦ ?_⟩
  · rcases (isHurwitzMonodromy_iff.mp hτ).1 ⟨0, hb⟩ with ⟨x, y, hxy, _⟩
    exact hxy (Subsingleton.elim x y)
  · have hsign : Equiv.Perm.sign (List.ofFn τ).prod = (-1 : ℤˣ) ^ b := by
      rw [map_list_prod]
      have hmap : (List.ofFn τ).map Equiv.Perm.sign = List.replicate b (-1 : ℤˣ) :=
        List.ext_getElem (by simp) fun i _ h2 ↦ by
          simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
          exact Equiv.Perm.IsSwap.sign_eq ((isHurwitzMonodromy_iff.mp hτ).1 ⟨i, by simpa using h2⟩)
      rw [hmap, List.prod_replicate]
    rw [(isHurwitzMonodromy_iff.mp hτ).2.1, map_one, hb.neg_one_pow] at hsign
    exact absurd hsign (by decide)

end HarrisSeveriClebschHurwitzPillar

end PaperLib.AlgebraicGeometry.Moduli
