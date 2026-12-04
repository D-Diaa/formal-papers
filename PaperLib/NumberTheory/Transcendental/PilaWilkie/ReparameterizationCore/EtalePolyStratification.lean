module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.BombieriPilaDet
public import Mathlib.Algebra.MvPolynomial.PDeriv

import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Iterated Partial Derivatives and Étale Polynomial Stratification

Paper-independent construction, from standard Lean axioms, of iterated formal partial derivatives
of real multivariate polynomials, the étale polynomial stratification of real hypersurfaces, fiber
finiteness along nonsingular coordinates, and o-minimal definability of universal étale polynomial
loci over `Real.OMinimalStructure`.

## Main definitions

- `PaperLib.Real.iterPderiv`: iterated formal partial derivative $\partial^\alpha P$ of a real
  multivariate polynomial along a multi-index $\alpha$.
- `PaperLib.Real.polyOfCoeff`: universal real multivariate polynomial of total degree at most $d$
  parameterized by its coefficient vector indexed by `PaperLib.Real.monomialSet`.

## Main results

- `PaperLib.Real.iterPderiv_def`, `PaperLib.Real.iterPderiv_zero`: explicit fold representation
  and zero multi-index identity for `PaperLib.Real.iterPderiv`.
- `PaperLib.Real.exists_etale_poly_cover`: étale polynomial stratification of real hypersurfaces.
- `PaperLib.Real.hasDerivAt_eval_insertNth`,
  `PaperLib.Real.finite_roots_insertNth_of_pderiv_ne`: directional derivative along an inserted
  coordinate and finiteness of polynomial roots on étale coordinate fibers.
- `PaperLib.Real.exists_polyOfCoeff_eq`: surjectivity of `PaperLib.Real.polyOfCoeff` onto
  polynomials of total degree at most $d$.
- `PaperLib.Real.isDefinable_etaleLocus`: o-minimal definability of the universal étale zero locus
  cut out by `PaperLib.Real.iterPderiv` and `PaperLib.Real.polyOfCoeff`.

## References

- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Real Real.OMinimalStructure

namespace PaperLib.Real

private lemma append_comp_natAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Fin.append a b ∘ Fin.natAdd m = b := funext (Fin.append_right a b)

private lemma append_split {m n : ℕ} (z : Fin (m + n) → ℝ) :
    Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m) = z :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

private noncomputable def iterPderivLin {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (List.finRange n).foldl
    (fun f i ↦ ((MvPolynomial.pderiv (R := ℝ) i).toLinearMap ^ α i).comp f) LinearMap.id

/-- Iterated formal partial derivative $\partial^\alpha P$ of a multivariate real polynomial
`P : MvPolynomial (Fin n) ℝ` along multi-index `α : Fin n → ℕ`. -/
noncomputable def iterPderiv {n : ℕ} (α : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  iterPderivLin α P

/-- Explicit `List.foldl` definition of `PaperLib.Real.iterPderiv`. -/
theorem iterPderiv_def {n : ℕ} (α : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) :
    iterPderiv α P =
      (List.finRange n).foldl (fun Q i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[α i] Q) P :=
  let rec go : ∀ (l : List (Fin n)) (f : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ),
      (l.foldl (fun g i ↦ ((MvPolynomial.pderiv (R := ℝ) i).toLinearMap ^ α i).comp g) f) P =
        l.foldl (fun Q i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[α i] Q) (f P)
    | [], _ => rfl
    | _ :: t, f => by
      simp only [List.foldl_cons, go t, LinearMap.comp_apply, pow_apply_eq_iterate]
      rfl
  go (List.finRange n) LinearMap.id

/-- Taking the zero-th iterated partial derivative `PaperLib.Real.iterPderiv` leaves any polynomial
unchanged. -/
@[simp]
theorem iterPderiv_zero {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    iterPderiv (0 : Fin n → ℕ) P = P := by
  rw [iterPderiv_def]
  exact (List.finRange n).recOn (motive := fun l ↦ ∀ Q,
    l.foldl (fun R i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[(0 : Fin n → ℕ) i] R) Q = Q)
    (fun _ ↦ rfl) (fun _ _ ih Q ↦ ih Q) P

private lemma pderiv_iterate_comm {n : ℕ} (i j : Fin n) (k : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv j ((MvPolynomial.pderiv (R := ℝ) i)^[k] P) =
      (MvPolynomial.pderiv (R := ℝ) i)^[k] (MvPolynomial.pderiv j P) := by
  induction k generalizing P with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply]; rw [ih, MvPolynomial.pderiv_comm]

private lemma iterPderiv_update_succ {n : ℕ} (α : Fin n → ℕ) (j : Fin n)
    (P : MvPolynomial (Fin n) ℝ) :
    iterPderiv (Function.update α j (α j + 1)) P = iterPderiv α (MvPolynomial.pderiv j P) := by
  simp only [iterPderiv_def]
  have hcongr : ∀ {β γ : Fin n → ℕ} (l : List (Fin n)), (∀ i ∈ l, β i = γ i) → ∀ Q,
      l.foldl (fun R i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[β i] R) Q =
        l.foldl (fun R i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[γ i] R) Q := fun l ↦
    l.recOn (fun _ _ ↦ rfl) fun a t ih h Q ↦ by
      simp only [List.foldl_cons, h a List.mem_cons_self]
      exact ih (fun i hi ↦ h i (List.mem_cons_of_mem a hi)) _
  have go : ∀ (l : List (Fin n)), l.Nodup → j ∈ l → ∀ Q, l.foldl (fun R i ↦
        (MvPolynomial.pderiv (R := ℝ) i)^[(Function.update α j (α j + 1)) i] R) Q =
        l.foldl (fun R i ↦ (MvPolynomial.pderiv (R := ℝ) i)^[α i] R) (MvPolynomial.pderiv j Q) :=
    fun l ↦ l.recOn (fun _ hj ↦ by simp at hj) fun a t ih hnd hj Q ↦ by
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd; simp only [List.foldl_cons]
      by_cases hja : j = a
      · subst hja; simp only [Function.update_self, Function.iterate_succ_apply]
        exact hcongr t (fun i hi ↦ Function.update_of_ne (fun h ↦ by subst h; exact ha hi) _ _) _
      · rw [Function.update_of_ne (Ne.symm hja),
          ih ht ((List.mem_cons.mp hj).resolve_left hja), pderiv_iterate_comm]
  exact go (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) P

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hpos : 0 < P.totalDegree) : ∃ j : Fin n, MvPolynomial.pderiv j P ≠ 0 := by
  obtain ⟨m, hm_supp, hm_max⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr fun h0 ↦ by simp [h0] at hpos)
    (fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k)
  have hm_pos : 0 < m.sum (fun _ k ↦ k) := hm_max ▸ hpos
  obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < m j := by
    by_contra hall; push Not at hall
    have : m.sum (fun _ k ↦ k) = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  refine ⟨j, fun hzero ↦ ?_⟩
  let s : Fin n →₀ ℕ := m - Finsupp.single j 1
  have hs_add : s + Finsupp.single j 1 = m := by
    ext i; by_cases hij : j = i <;> [(subst hij; simp [s]; omega); simp [s, hij]]
  have hnat : s j + 1 = m j := by
    simpa [Finsupp.single_apply] using congrFun (congrArg DFunLike.coe hs_add) j
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) ℝ ↦ Q.coeff s) hzero
  rw [MvPolynomial.coeff_pderiv, hs_add, (by exact_mod_cast hnat : (s j : ℝ) + 1 = m j),
    show (0 : MvPolynomial (Fin n) ℝ).coeff s = 0 by simp] at hcoeff
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm_supp) (Nat.cast_ne_zero.mpr (by omega))
    hcoeff

private lemma exists_etale_poly_cover_aux :
    ∀ (k : ℕ) {n : ℕ} {P : MvPolynomial (Fin n) ℝ},
      P ≠ 0 → P.totalDegree ≤ k → ∀ {x : Fin n → ℝ}, MvPolynomial.eval x P = 0 →
      ∃ (α : Fin n → ℕ) (j : Fin n), ∑ i : Fin n, α i < P.totalDegree ∧ iterPderiv α P ≠ 0 ∧
        (iterPderiv α P).totalDegree ≤ P.totalDegree ∧ MvPolynomial.eval x (iterPderiv α P) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.pderiv j (iterPderiv α P)) ≠ 0 := by
  have hdeg0 : ∀ {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ},
      P ≠ 0 → P.totalDegree = 0 → MvPolynomial.eval x P = 0 → False := fun hP h0 hx ↦ by
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, MvPolynomial.eval_C] at hx; exact hP (by rw [hC, hx, map_zero])
  intro k; induction k with
  | zero => intro _ _ hP hdeg _ hx; exact (hdeg0 hP (by omega) hx).elim
  | succ k ih =>
    intro n P hP hdeg x hx; by_cases h0 : P.totalDegree = 0
    · exact (hdeg0 hP h0 hx).elim
    · have hpos : 0 < P.totalDegree := Nat.pos_of_ne_zero h0
      obtain ⟨j, hj_ne⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hpos
      by_cases hj_ev : MvPolynomial.eval x (MvPolynomial.pderiv j P) = 0
      · have hdeg_le := MvPolynomial.totalDegree_pderiv_le j P
        obtain ⟨α', j', hsum', hne', htd', hev', hpd'⟩ := ih hj_ne (by omega) hj_ev
        have hsum := Finset.sum_update_of_mem (Finset.mem_univ j) α' (α' j + 1)
        have herase := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j)
        rw [Finset.sdiff_singleton_eq_erase] at hsum
        exact ⟨Function.update α' j (α' j + 1), j', by omega, by rwa [iterPderiv_update_succ],
          by rw [iterPderiv_update_succ]; omega, by rwa [iterPderiv_update_succ],
          by rwa [iterPderiv_update_succ]⟩
      · exact ⟨0, j, by simpa using hpos, by simpa using hP, by simp, by simpa using hx,
          by simpa using hj_ev⟩

/-- **Étale polynomial stratification of real hypersurfaces.**
For any nonzero polynomial $P \in \mathbb{R}[X_0, \dots, X_{n-1}]$ of total degree at most $d$
and any zero $x \in \mathbb{R}^n$ of $P$, there exist a multi-index $\alpha \in \mathbb{N}^n$ with
$\sum_i \alpha_i < d$ and a coordinate $j \in \mathrm{Fin}\, n$ such that
$Q := \partial^\alpha P$ (`PaperLib.Real.iterPderiv`) is nonzero of total degree at most $d$,
vanishes at $x$, and satisfies $(\partial_j Q)(x) \ne 0$. -/
theorem exists_etale_poly_cover {n d : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ d) {x : Fin n → ℝ} (hx : MvPolynomial.eval x P = 0) :
    ∃ (α : Fin n → ℕ) (j : Fin n),
      ∑ i : Fin n, α i < d ∧ iterPderiv α P ≠ 0 ∧ (iterPderiv α P).totalDegree ≤ d ∧
      MvPolynomial.eval x (iterPderiv α P) = 0 ∧
      MvPolynomial.eval x (MvPolynomial.pderiv j (iterPderiv α P)) ≠ 0 := by
  obtain ⟨α, j, hsum, hne, htd, hev, hpd⟩ := exists_etale_poly_cover_aux d hP hdeg hx
  exact ⟨α, j, lt_of_lt_of_le hsum hdeg, hne, htd.trans hdeg, hev, hpd⟩

/-- Derivative of the coordinate slice $t \mapsto Q(\mathrm{insert}_j(t, y))$ of a real
multivariate polynomial `Q : MvPolynomial (Fin (n + 1)) ℝ` at `z`. -/
theorem hasDerivAt_eval_insertNth {n : ℕ} (j : Fin (n + 1)) (y : Fin n → ℝ) (z : ℝ)
    (Q : MvPolynomial (Fin (n + 1)) ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t y) Q)
      (MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j z y) (MvPolynomial.pderiv j Q)) z := by
  have heq : ∀ t : ℝ, Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j z y) j t =
      Fin.insertNth (α := fun _ ↦ ℝ) j t y := fun t ↦
    funext (Fin.succAboveCases j (by simp) (fun k ↦ by simp [j.succAbove_ne k]))
  simpa only [heq] using MvPolynomial.hasDerivAt_eval_update Q
    (Fin.insertNth (α := fun _ ↦ ℝ) j z y) j z

/-- If $(\partial_j Q)(\mathrm{insert}_j(t_0, y)) \ne 0$ for some $t_0 \in \mathbb{R}$, then the
univariate zero set $\{t \in \mathbb{R} : Q(\mathrm{insert}_j(t, y)) = 0\}$ is finite. -/
theorem finite_roots_insertNth_of_pderiv_ne {n : ℕ} (j : Fin (n + 1)) (y : Fin n → ℝ)
    (Q : MvPolynomial (Fin (n + 1)) ℝ) (hex : ∃ t₀ : ℝ,
      MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t₀ y) (MvPolynomial.pderiv j Q) ≠ 0) :
    {t : ℝ | MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t y) Q = 0}.Finite := by
  obtain ⟨t₀, ht₀⟩ := hex
  let sp : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (Fin.insertNth (α := fun _ ↦ Polynomial ℝ) j Polynomial.X (fun r ↦ Polynomial.C (y r))) Q
  have hev : ∀ t : ℝ, sp.eval t = MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t y) Q := by
    clear ht₀; intro t; dsimp only [sp]; induction Q using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ ihp ihq => simp only [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, ihp, ihq]
    | mul_X _ i ihp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
        MvPolynomial.eval_X, ihp]; congr 1
      exact Fin.succAboveCases j (by simp) (fun _ ↦ by simp) i
  have hp_ne : sp ≠ 0 := fun h0 ↦ by
    have hd := hasDerivAt_eval_insertNth j y t₀ Q
    rw [show (fun t : ℝ ↦ MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t y) Q) = fun _ ↦ 0
      from funext fun t ↦ by rw [← hev, h0, Polynomial.eval_zero]] at hd
    exact ht₀ (hd.unique (hasDerivAt_const t₀ (0 : ℝ)))
  exact sp.roots.toFinset.finite_toSet.subset fun t ht ↦ by
    simpa [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hev] using ht

/-- Universal real multivariate polynomial of total degree at most `d` in `n` variables associated
to a coefficient vector indexed by `PaperLib.Real.monomialSet n d`. -/
noncomputable def polyOfCoeff (n d : ℕ) (c : Fin (monomialSet n d).card → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ k : Fin (monomialSet n d).card, c k • MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm ((monomialSet n d).equivFin.symm k).1) (1 : ℝ)

/-- Every real multivariate polynomial `P : MvPolynomial (Fin n) ℝ` of total degree at most `d`
equals `PaperLib.Real.polyOfCoeff n d c` for some coefficient vector `c`. -/
theorem exists_polyOfCoeff_eq {n d : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hdeg : P.totalDegree ≤ d) :
    ∃ c : Fin (monomialSet n d).card → ℝ, polyOfCoeff n d c = P := by
  let e := (monomialSet n d).equivFin
  refine ⟨fun k ↦ P.coeff (Finsupp.equivFunOnFinite.symm (e.symm k).1), ?_⟩
  ext m; simp only [polyOfCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ P.support
  · have hm_mem : (m : Fin n → ℕ) ∈ monomialSet n d := mem_monomialSet_iff.mpr <| by
      have hle := Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle; exact hle.trans hdeg
    let k₀ := e ⟨(m : Fin n → ℕ), hm_mem⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀, e]
    · intro k _ hk_ne
      have hne : Finsupp.equivFunOnFinite.symm (e.symm k).1 ≠ m := fun heq ↦ hk_ne <| by
        simpa [k₀, e] using congrArg e
          (Subtype.ext (by simpa using congrArg DFunLike.coe heq) : e.symm k = ⟨_, hm_mem⟩)
      simp [hne, e]
    · exact fun h ↦ (h (Finset.mem_univ k₀)).elim
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with heq <;> [exact heq ▸ MvPolynomial.notMem_support_iff.mp hm; rfl]

/-- O-minimal definability of the universal étale zero locus
$\{(c, x) : (\partial^\alpha P_c)(x) = 0 \land (\partial_j \partial^\alpha P_c)(x) \ne 0\}$
parameterized by `PaperLib.Real.polyOfCoeff` and `PaperLib.Real.iterPderiv`. -/
theorem isDefinable_etaleLocus (D : OMinimalStructure) (n d : ℕ) (α : Fin n → ℕ)
    (j : Fin n) :
    D.IsDefinable {z : Fin ((monomialSet n d).card + n) → ℝ |
      let M := (monomialSet n d).card
      let Q := iterPderiv α (polyOfCoeff n d (z ∘ Fin.castAdd n))
      MvPolynomial.eval (z ∘ Fin.natAdd M) Q = 0 ∧
        MvPolynomial.eval (z ∘ Fin.natAdd M) (MvPolynomial.pderiv j Q) ≠ 0} := by
  let M := (monomialSet n d).card
  let univP (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
      MvPolynomial (Fin (M + n)) ℝ :=
    ∑ k : Fin M, MvPolynomial.X (Fin.castAdd n k) * MvPolynomial.rename (Fin.natAdd M)
      (L (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ((monomialSet n d).equivFin.symm k).1) (1 : ℝ)))
  have hev : ∀ (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (c : Fin M → ℝ)
      (x : Fin n → ℝ), MvPolynomial.eval (Fin.append c x) (univP L) =
        MvPolynomial.eval x (L (polyOfCoeff n d c)) := fun L c x ↦ by
    simp only [univP, polyOfCoeff, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [LinearMap.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.eval_X,
        Fin.append_left, MvPolynomial.eval_C, MvPolynomial.eval_rename, append_comp_natAdd]
  let L₁ := iterPderivLin α; let L₂ := (MvPolynomial.pderiv (R := ℝ) j).toLinearMap.comp L₁
  refine ((Real.OMinimalStructure.IsDefinable.poly_zero D (univP L₁)).inter
    (Real.OMinimalStructure.IsDefinable.poly_zero D (univP L₂)).compl).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  conv_lhs => rw [← append_split z]
  rw [hev L₁, hev L₂]; rfl

end PaperLib.Real
