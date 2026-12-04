module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Geigle–Lenzing Coordinate Algebras: Monic Tower Presentation and Reduced Monomial Basis

Constructs the iterated monic `AdjoinRoot` tower presentation and the global reduced monomial
$k$-basis of `WeightedCoordAlg p lam` ($S(\mathbf{p}, \boldsymbol{\lambda})$):

1. **Iterated monic `AdjoinRoot` tower**: base isomorphism `zeroAlgEquiv` with
   `MvPolynomial (Fin 2) k`, natural tower embedding `castSuccAlgHom`, binomial `stepPoly`
   ($T^{p_{n+2}} - (x_1^{p_1} - \lambda_n x_0^{p_0})$, monic when `0 < p (Fin.last (n + 2))`),
   and inductive isomorphism `succAlgEquiv` with `AdjoinRoot (stepPoly p lam)`.
2. **Global reduced monomial basis**: index set `ReducedMonomialIdx p`, reduced monomial evaluator
   `reducedMonomial`, standard `MvPolynomial (Fin 2) k` monomial basis `mvPolyFinTwoBasis`, global
   $k$-basis `reducedMonomialBasis` for positive weights `0 < p i`, freeness `free_of_pos`, and
   nontriviality `nontrivial_of_pos` / `instNontrivialOfFactPos`.

## Main declarations

* `AlgebraicGeometry.WeightedCoordAlg.zeroAlgEquiv`,
  `AlgebraicGeometry.WeightedCoordAlg.castSuccAlgHom`,
  `AlgebraicGeometry.WeightedCoordAlg.stepBaseElem`,
  `AlgebraicGeometry.WeightedCoordAlg.stepPoly`,
  `AlgebraicGeometry.WeightedCoordAlg.succAlgEquiv`
* `AlgebraicGeometry.ReducedMonomialIdx`,
  `AlgebraicGeometry.WeightedCoordAlg.reducedMonomial`,
  `AlgebraicGeometry.WeightedCoordAlg.mvPolyFinTwoBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.reducedMonomialBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.free_of_pos`,
  `AlgebraicGeometry.WeightedCoordAlg.nontrivial_of_pos`,
  `AlgebraicGeometry.WeightedCoordAlg.instNontrivialOfFactPos`
-/

public section

namespace AlgebraicGeometry

universe u

namespace WeightedCoordAlg

section TowerPresentation

variable {k : Type u} [CommRing k]

/-- For `n = 0` (`t = 2`), `WeightedCoordAlg p lam` is isomorphic as a $k$-algebra to
`MvPolynomial (Fin 2) k`. -/
noncomputable def zeroAlgEquiv (p : Fin 2 → ℕ) (lam : Fin 0 → k) :
    WeightedCoordAlg p lam ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom (lift MvPolynomial.X fun j ↦ Fin.elim0 j) (mk p lam)
    (MvPolynomial.algHom_ext fun i ↦ by
      change lift MvPolynomial.X (fun j ↦ Fin.elim0 j) (mk p lam (MvPolynomial.X i)) =
        MvPolynomial.X i
      rw [lift_mk, MvPolynomial.aeval_X])
    (algHom_ext fun i ↦ by
      change mk p lam (lift MvPolynomial.X (fun j ↦ Fin.elim0 j) (gen p lam i)) = gen p lam i
      rw [lift_gen, mk_X])

/-- Image of generator `gen p lam i` under `zeroAlgEquiv p lam`. -/
@[simp, grind =] theorem zeroAlgEquiv_gen (p : Fin 2 → ℕ) (lam : Fin 0 → k) (i : Fin 2) :
    zeroAlgEquiv p lam (gen p lam i) = MvPolynomial.X i := by
  change lift MvPolynomial.X (fun j ↦ Fin.elim0 j) (gen p lam i) = MvPolynomial.X i
  rw [lift_gen]

/-- Evaluation of `zeroAlgEquiv p lam` on a quotient image `mk p lam f`. -/
@[simp, grind =] theorem zeroAlgEquiv_mk (p : Fin 2 → ℕ) (lam : Fin 0 → k)
    (f : MvPolynomial (Fin 2) k) : zeroAlgEquiv p lam (mk p lam f) = f := by
  change lift MvPolynomial.X (fun j ↦ Fin.elim0 j) (mk p lam f) = f
  rw [lift_mk, MvPolynomial.aeval_X_left]; rfl

/-- Inverse evaluation of `zeroAlgEquiv p lam` as `WeightedCoordAlg.mk p lam`. -/
@[simp, grind =] theorem zeroAlgEquiv_symm_apply (p : Fin 2 → ℕ) (lam : Fin 0 → k)
    (f : MvPolynomial (Fin 2) k) : (zeroAlgEquiv p lam).symm f = mk p lam f := by rfl

/-- Preimage of indeterminate `X i` under `zeroAlgEquiv p lam`. -/
@[grind =] theorem zeroAlgEquiv_symm_X (p : Fin 2 → ℕ) (lam : Fin 0 → k) (i : Fin 2) :
    (zeroAlgEquiv p lam).symm (MvPolynomial.X i) = gen p lam i := by
  rw [zeroAlgEquiv_symm_apply, mk_X]

/-- Natural tower $k$-algebra homomorphism embedding `WeightedCoordAlg (Fin.init p) (Fin.init lam)`
into `WeightedCoordAlg p lam`. -/
noncomputable def castSuccAlgHom {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    WeightedCoordAlg (Fin.init p) (Fin.init lam) →ₐ[k] WeightedCoordAlg p lam :=
  lift (fun i : Fin (n + 2) ↦ gen p lam i.castSucc) fun j ↦ by
    have hj : j.succ.succ.castSucc = j.castSucc.succ.succ := by
      rw [Fin.succ_castSucc, Fin.succ_castSucc]
    have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
    have h1 : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := rfl
    change gen p lam j.succ.succ.castSucc ^ p j.succ.succ.castSucc =
      gen p lam (1 : Fin (n + 2)).castSucc ^ p (1 : Fin (n + 2)).castSucc -
        algebraMap k _ (lam j.castSucc) *
          gen p lam (0 : Fin (n + 2)).castSucc ^ p (0 : Fin (n + 2)).castSucc
    rw [hj, h0, h1]; exact gen_pow_succ_succ p lam j.castSucc

/-- Image of generator `i` under the tower embedding `castSuccAlgHom p lam`. -/
@[simp, grind =] theorem castSuccAlgHom_gen {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k)
    (i : Fin (n + 2)) :
    castSuccAlgHom p lam (gen (Fin.init p) (Fin.init lam) i) = gen p lam i.castSucc := by
  change lift _ _ (gen (Fin.init p) (Fin.init lam) i) = _; rw [lift_gen]

/-- Base element $b_n = x_1^{p_1} - \lambda_n x_0^{p_0}$ in
`WeightedCoordAlg (Fin.init p) (Fin.init lam)`. -/
noncomputable def stepBaseElem {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    WeightedCoordAlg (Fin.init p) (Fin.init lam) :=
  gen (Fin.init p) (Fin.init lam) 1 ^ p 1 -
    algebraMap k _ (lam (Fin.last n)) * gen (Fin.init p) (Fin.init lam) 0 ^ p 0

/-- Definitional unfolding of `stepBaseElem`. -/
theorem stepBaseElem_def {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    stepBaseElem p lam =
      gen (Fin.init p) (Fin.init lam) 1 ^ p 1 -
        algebraMap k _ (lam (Fin.last n)) * gen (Fin.init p) (Fin.init lam) 0 ^ p 0 := by rfl

/-- The binomial $T^{p_{n+2}} - b_n$ over `WeightedCoordAlg (Fin.init p) (Fin.init lam)`
(monic whenever `0 < p (Fin.last (n + 2))`). -/
noncomputable def stepPoly {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    Polynomial (WeightedCoordAlg (Fin.init p) (Fin.init lam)) :=
  Polynomial.X ^ p (Fin.last (n + 2)) - Polynomial.C (stepBaseElem p lam)

/-- Definitional unfolding of `stepPoly`. -/
theorem stepPoly_def {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    stepPoly p lam =
      Polynomial.X ^ p (Fin.last (n + 2)) - Polynomial.C (stepBaseElem p lam) := by rfl

private noncomputable def succForwardHom {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    WeightedCoordAlg p lam →ₐ[k] AdjoinRoot (stepPoly p lam) :=
  lift
    (Fin.lastCases (AdjoinRoot.root (stepPoly p lam)) fun i : Fin (n + 2) ↦
      AdjoinRoot.of (stepPoly p lam) (gen (Fin.init p) (Fin.init lam) i))
    fun j ↦ by
      have h0 : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := rfl
      have h1 : (1 : Fin (n + 3)) = (1 : Fin (n + 2)).castSucc := rfl
      refine j.lastCases ?_ fun j' ↦ ?_
      · have hlast : (Fin.last n).succ.succ = Fin.last (n + 2) := by ext; simp
        rw [hlast, Fin.lastCases_last, h0, h1, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        have hroot : AdjoinRoot.root (stepPoly p lam) ^ p (Fin.last (n + 2)) -
            AdjoinRoot.of (stepPoly p lam) (stepBaseElem p lam) = 0 := by
          have hr := AdjoinRoot.eval₂_root (stepPoly p lam)
          conv at hr => arg 1; arg 3; rw [stepPoly_def]
          simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] using hr
        rw [sub_eq_zero.mp hroot, stepBaseElem_def, map_sub, map_mul, map_pow, map_pow,
          IsScalarTower.algebraMap_apply k (WeightedCoordAlg (Fin.init p) (Fin.init lam))
            (AdjoinRoot (stepPoly p lam)), AdjoinRoot.algebraMap_eq]
        rfl
      · have hj' : j'.castSucc.succ.succ = j'.succ.succ.castSucc := by
          rw [Fin.succ_castSucc, Fin.succ_castSucc]
        rw [hj', h0, h1, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        have hrel := gen_pow_succ_succ (Fin.init p) (Fin.init lam) j'
        have hpj : (Fin.init p) j'.succ.succ = p j'.succ.succ.castSucc := rfl
        have hp1 : (Fin.init p) 1 = p (1 : Fin (n + 2)).castSucc := rfl
        have hp0 : (Fin.init p) 0 = p (0 : Fin (n + 2)).castSucc := rfl
        have hlam : (Fin.init lam) j' = lam j'.castSucc := rfl
        rw [← map_pow, ← hpj, hrel, map_sub, map_mul, map_pow, map_pow, hp1, hp0, hlam,
          IsScalarTower.algebraMap_apply k (WeightedCoordAlg (Fin.init p) (Fin.init lam))
            (AdjoinRoot (stepPoly p lam)), AdjoinRoot.algebraMap_eq]

private noncomputable def succBackwardHom {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    AdjoinRoot (stepPoly p lam) →ₐ[k] WeightedCoordAlg p lam :=
  AdjoinRoot.liftAlgHom (stepPoly p lam) (castSuccAlgHom p lam) (gen p lam (Fin.last (n + 2))) <| by
    rw [stepPoly_def]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, RingHom.coe_coe]
    rw [stepBaseElem_def, map_sub, map_mul, map_pow, map_pow, castSuccAlgHom_gen,
      castSuccAlgHom_gen, AlgHom.commutes]
    have hlast : (Fin.last n).succ.succ = Fin.last (n + 2) := by ext; simp
    have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
    have h1 : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := rfl
    rw [← hlast, h0, h1, gen_pow_succ_succ p lam (Fin.last n), sub_self]

/-- Inductive tower $k$-algebra isomorphism
$S(\mathbf{p}, \boldsymbol{\lambda}) \simeq_k R_n[T] / \langle T^{p_{n+2}} - b_n \rangle$. -/
noncomputable def succAlgEquiv {n : ℕ} (p : Fin (n + 3) → ℕ) (lam : Fin (n + 1) → k) :
    WeightedCoordAlg p lam ≃ₐ[k] AdjoinRoot (stepPoly p lam) :=
  AlgEquiv.ofAlgHom (succForwardHom p lam) (succBackwardHom p lam)
    (AdjoinRoot.algHom_ext'
      (algHom_ext fun i ↦ by simp [succForwardHom, succBackwardHom, AdjoinRoot.ofAlgHom])
      (by simp [succForwardHom, succBackwardHom]))
    (algHom_ext fun i ↦ i.lastCases (by simp [succForwardHom, succBackwardHom])
      fun i' ↦ by simp [succForwardHom, succBackwardHom])

/-- `succAlgEquiv p lam` maps the last generator `gen p lam (Fin.last (n + 2))` to the adjoined
root of `stepPoly p lam`. -/
@[simp, grind =] theorem succAlgEquiv_gen_last {n : ℕ} (p : Fin (n + 3) → ℕ)
    (lam : Fin (n + 1) → k) :
    succAlgEquiv p lam (gen p lam (Fin.last (n + 2))) = AdjoinRoot.root (stepPoly p lam) := by
  change succForwardHom p lam (gen p lam (Fin.last (n + 2))) = _; simp [succForwardHom]

/-- `succAlgEquiv p lam` maps earlier generators `gen p lam i.castSucc` to the base inclusion
`AdjoinRoot.of (stepPoly p lam)`. -/
@[simp, grind =] theorem succAlgEquiv_gen_castSucc {n : ℕ} (p : Fin (n + 3) → ℕ)
    (lam : Fin (n + 1) → k) (i : Fin (n + 2)) :
    succAlgEquiv p lam (gen p lam i.castSucc) =
      AdjoinRoot.of (stepPoly p lam) (gen (Fin.init p) (Fin.init lam) i) := by
  change succForwardHom p lam (gen p lam i.castSucc) = _; simp [succForwardHom]

/-- Inverse image of `AdjoinRoot.root (stepPoly p lam)` under `succAlgEquiv p lam`. -/
@[simp, grind =] theorem succAlgEquiv_symm_root {n : ℕ} (p : Fin (n + 3) → ℕ)
    (lam : Fin (n + 1) → k) :
    (succAlgEquiv p lam).symm (AdjoinRoot.root (stepPoly p lam)) =
      gen p lam (Fin.last (n + 2)) := by
  change succBackwardHom p lam (AdjoinRoot.root (stepPoly p lam)) = _; simp [succBackwardHom]

/-- Inverse image of `AdjoinRoot.of (stepPoly p lam) x` under `succAlgEquiv p lam`. -/
@[simp, grind =] theorem succAlgEquiv_symm_of {n : ℕ} (p : Fin (n + 3) → ℕ)
    (lam : Fin (n + 1) → k) (x : WeightedCoordAlg (Fin.init p) (Fin.init lam)) :
    (succAlgEquiv p lam).symm (AdjoinRoot.of (stepPoly p lam) x) = castSuccAlgHom p lam x := by
  change succBackwardHom p lam (AdjoinRoot.of (stepPoly p lam) x) = _; simp [succBackwardHom]

end TowerPresentation

end WeightedCoordAlg

/-- The global reduced monomial index set
$\mathcal{B}_{\mathrm{red}}(\mathbf{p}) =
\mathbb{N} \times \mathbb{N} \times \prod_{j=0}^{n-1} \{0, \dots, p_{j+2} - 1\}$. -/
abbrev ReducedMonomialIdx {n : ℕ} (p : Fin (n + 2) → ℕ) : Type :=
  ℕ × ℕ × ∀ j : Fin n, Fin (p j.succ.succ)

namespace WeightedCoordAlg

section GlobalReducedBasis

variable {k : Type u} [CommRing k]

/-- Evaluates `(u₀, u₁, r) : ReducedMonomialIdx p` to
$x_0^{u_0} x_1^{u_1} \prod_{j=0}^{n-1} x_{j+2}^{r_j}$ in `WeightedCoordAlg p lam`. -/
noncomputable def reducedMonomial {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (idx : ReducedMonomialIdx p) : WeightedCoordAlg p lam :=
  gen p lam 0 ^ idx.1 * gen p lam 1 ^ idx.2.1 *
    ∏ j : Fin n, gen p lam j.succ.succ ^ (idx.2.2 j : ℕ)

/-- Definitional unfolding of `reducedMonomial`. -/
theorem reducedMonomial_def {n : ℕ} (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (idx : ReducedMonomialIdx p) :
    reducedMonomial p lam idx =
      gen p lam 0 ^ idx.1 * gen p lam 1 ^ idx.2.1 *
        ∏ j : Fin n, gen p lam j.succ.succ ^ (idx.2.2 j : ℕ) := by rfl

/-- The zero multi-index evaluates under `reducedMonomial` to `1`. -/
@[simp, grind =] theorem reducedMonomial_zero_idx {n : ℕ} {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    reducedMonomial p lam (0, 0, fun j ↦ ⟨0, hp j.succ.succ⟩) = 1 := by
  simp [reducedMonomial_def]

private def idxZeroEquiv (p : Fin 2 → ℕ) : (ℕ × ℕ) ≃ ReducedMonomialIdx p where
  toFun u := (u.1, u.2, fun j ↦ Fin.elim0 j)
  invFun idx := (idx.1, idx.2.1)
  left_inv _ := rfl
  right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j))

private lemma init_succ_succ_eq {n : ℕ} (p : Fin (n + 3) → ℕ) (j : Fin n) :
    (Fin.init p) j.succ.succ = p j.castSucc.succ.succ := by
  change p j.succ.succ.castSucc = p j.castSucc.succ.succ
  rw [Fin.succ_castSucc, Fin.succ_castSucc]

private lemma last_succ_succ_eq {n : ℕ} (p : Fin (n + 3) → ℕ) :
    p (Fin.last n).succ.succ = p (Fin.last (n + 2)) :=
  congrArg p (by ext; simp)

private def idxSuccEquiv {n : ℕ} (p : Fin (n + 3) → ℕ) :
    (ReducedMonomialIdx (Fin.init p) × Fin (p (Fin.last (n + 2)))) ≃ ReducedMonomialIdx p where
  toFun pair :=
    (pair.1.1, pair.1.2.1,
      Fin.lastCases (motive := fun j : Fin (n + 1) ↦ Fin (p j.succ.succ))
        (pair.2.cast (last_succ_succ_eq p).symm)
        fun j : Fin n ↦ (pair.1.2.2 j).cast (init_succ_succ_eq p j))
  invFun idx :=
    ((idx.1, idx.2.1, fun j : Fin n ↦ (idx.2.2 j.castSucc).cast (init_succ_succ_eq p j).symm),
      (idx.2.2 (Fin.last n)).cast (last_succ_succ_eq p))
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦
    Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun j ↦ by
      dsimp only; rw [Fin.lastCases_castSucc]; exact Fin.ext rfl)))
      (by dsimp only; rw [Fin.lastCases_last]; exact Fin.ext rfl)
  right_inv := fun ⟨_, _, _⟩ ↦
    Prod.ext rfl (Prod.ext rfl (funext fun j ↦ j.lastCases
      (by dsimp only; rw [Fin.lastCases_last]; exact Fin.ext rfl)
      fun j' ↦ by dsimp only; rw [Fin.lastCases_castSucc]; exact Fin.ext rfl))

variable (k) in
/-- The standard monomial $k$-basis of `MvPolynomial (Fin 2) k` indexed by `ℕ × ℕ`. -/
noncomputable def mvPolyFinTwoBasis :
    Module.Basis (ℕ × ℕ) k (MvPolynomial (Fin 2) k) :=
  (MvPolynomial.basisMonomials (Fin 2) k).reindex
    (Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ))

/-- Evaluation of `mvPolyFinTwoBasis k` at exponent pair `u : ℕ × ℕ`. -/
@[simp, grind =] theorem mvPolyFinTwoBasis_apply (u : ℕ × ℕ) :
    mvPolyFinTwoBasis k u = MvPolynomial.X 0 ^ u.1 * MvPolynomial.X 1 ^ u.2 := by
  rw [mvPolyFinTwoBasis, Module.Basis.reindex_apply, MvPolynomial.coe_basisMonomials]
  dsimp only
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    Fin.prod_univ_two]
  rfl

private noncomputable def reducedMonomialBasisNontrivial [Nontrivial k] :
    ∀ {n : ℕ} {p : Fin (n + 2) → ℕ}, (∀ i, 0 < p i) → ∀ (lam : Fin n → k),
      Module.Basis (ReducedMonomialIdx p) k (WeightedCoordAlg p lam)
  | 0, p, _, lam =>
      ((mvPolyFinTwoBasis k).map (zeroAlgEquiv p lam).symm.toLinearEquiv).reindex (idxZeroEquiv p)
  | n + 1, p, hp, lam =>
      let hp' : ∀ i : Fin (n + 2), 0 < (Fin.init p) i := fun i ↦ hp i.castSucc
      let ih := reducedMonomialBasisNontrivial (p := Fin.init p) hp' (Fin.init lam)
      let idx₀ : ReducedMonomialIdx (Fin.init p) := (0, 0, fun j ↦ ⟨0, hp' j.succ.succ⟩)
      have _ : Nontrivial (WeightedCoordAlg (Fin.init p) (Fin.init lam)) :=
        ⟨⟨ih idx₀, 0, ih.ne_zero idx₀⟩⟩
      have hmonic : (stepPoly p lam).Monic :=
        Polynomial.monic_X_pow_sub_C (stepBaseElem p lam) (hp (Fin.last (n + 2))).ne'
      have hdeg : (stepPoly p lam).natDegree = p (Fin.last (n + 2)) :=
        Polynomial.natDegree_X_pow_sub_C (stepBaseElem p lam)
      let pb : Module.Basis (Fin (p (Fin.last (n + 2))))
          (WeightedCoordAlg (Fin.init p) (Fin.init lam)) (AdjoinRoot (stepPoly p lam)) :=
        (AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdeg)
      ((ih.smulTower pb).map (succAlgEquiv p lam).symm.toLinearEquiv).reindex (idxSuccEquiv p)

private lemma reducedMonomialBasisNontrivial_apply [Nontrivial k] :
    ∀ {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
      (idx : ReducedMonomialIdx p),
      reducedMonomialBasisNontrivial hp lam idx = reducedMonomial p lam idx
  | 0, p, _, lam, idx => by
      change (((mvPolyFinTwoBasis k).map (zeroAlgEquiv p lam).symm.toLinearEquiv).reindex
        (idxZeroEquiv p)) idx = _
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply, mvPolyFinTwoBasis_apply]
      dsimp only [idxZeroEquiv, Equiv.coe_fn_symm_mk, AlgEquiv.toLinearEquiv_apply]
      simp [reducedMonomial_def]
  | n + 1, p, hp, lam, idx => by
      let hp' : ∀ i : Fin (n + 2), 0 < (Fin.init p) i := fun i ↦ hp i.castSucc
      set ih := reducedMonomialBasisNontrivial (p := Fin.init p) hp' (Fin.init lam)
      let idx₀ : ReducedMonomialIdx (Fin.init p) := (0, 0, fun j ↦ ⟨0, hp' j.succ.succ⟩)
      have _ : Nontrivial (WeightedCoordAlg (Fin.init p) (Fin.init lam)) :=
        ⟨⟨ih idx₀, 0, ih.ne_zero idx₀⟩⟩
      have hmonic : (stepPoly p lam).Monic :=
        Polynomial.monic_X_pow_sub_C (stepBaseElem p lam) (hp (Fin.last (n + 2))).ne'
      have hdeg : (stepPoly p lam).natDegree = p (Fin.last (n + 2)) :=
        Polynomial.natDegree_X_pow_sub_C (stepBaseElem p lam)
      set pb : Module.Basis (Fin (p (Fin.last (n + 2))))
          (WeightedCoordAlg (Fin.init p) (Fin.init lam)) (AdjoinRoot (stepPoly p lam)) :=
        (AdjoinRoot.powerBasis' hmonic).basis.reindex (finCongr hdeg)
      change (((ih.smulTower pb).map (succAlgEquiv p lam).symm.toLinearEquiv).reindex
        (idxSuccEquiv p)) idx = _
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.smulTower_apply]
      set pair := (idxSuccEquiv p).symm idx
      have hpb : pb pair.2 = AdjoinRoot.root (stepPoly p lam) ^ (pair.2 : ℕ) := by
        rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]; rfl
      have hp1 : pair.1.1 = idx.1 := rfl
      have hp2 : pair.1.2.1 = idx.2.1 := rfl
      rw [hpb, Algebra.smul_def, AdjoinRoot.algebraMap_eq, AlgEquiv.toLinearEquiv_apply, map_mul,
        map_pow, succAlgEquiv_symm_of, succAlgEquiv_symm_root,
        reducedMonomialBasisNontrivial_apply (p := Fin.init p) hp' (Fin.init lam) pair.1,
        reducedMonomial_def, hp1, hp2, map_mul, map_mul, map_pow, map_pow, map_prod,
        castSuccAlgHom_gen, castSuccAlgHom_gen]
      have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
      have h1 : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := rfl
      have hprod : (∏ j : Fin n,
          castSuccAlgHom p lam
            (gen (Fin.init p) (Fin.init lam) j.succ.succ ^ (pair.1.2.2 j : ℕ))) *
          gen p lam (Fin.last (n + 2)) ^ (pair.2 : ℕ) =
          ∏ j : Fin (n + 1), gen p lam j.succ.succ ^ (idx.2.2 j : ℕ) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_pow, castSuccAlgHom_gen, show j.succ.succ.castSucc = j.castSucc.succ.succ by
          rw [Fin.succ_castSucc, Fin.succ_castSucc]]
        rfl
      rw [h0, h1, reducedMonomial_def, mul_assoc (_ * _), hprod]

/-- **Global reduced monomial $k$-basis** of `WeightedCoordAlg p lam` for positive weights
`0 < p i`, indexed by `ReducedMonomialIdx p`. -/
noncomputable def reducedMonomialBasis {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : Module.Basis (ReducedMonomialIdx p) k (WeightedCoordAlg p lam) := by
  classical
  exact if hk : Nontrivial k then
    @reducedMonomialBasisNontrivial k _ hk n p hp lam
  else
    have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    have : Subsingleton (WeightedCoordAlg p lam) := Module.subsingleton k _
    Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _)

/-- Each basis vector `reducedMonomialBasis hp lam idx` equals `reducedMonomial p lam idx`. -/
@[simp, grind =] theorem reducedMonomialBasis_apply {n : ℕ} {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) (idx : ReducedMonomialIdx p) :
    reducedMonomialBasis hp lam idx = reducedMonomial p lam idx := by
  rw [reducedMonomialBasis]; split_ifs with hk
  · exact @reducedMonomialBasisNontrivial_apply k _ hk n p hp lam idx
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    have : Subsingleton (WeightedCoordAlg p lam) := Module.subsingleton k _
    exact Subsingleton.elim _ _

/-- For positive weights `0 < p i`, `WeightedCoordAlg p lam` is a free $k$-module. -/
theorem free_of_pos {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Free k (WeightedCoordAlg p lam) :=
  Module.Free.of_basis (reducedMonomialBasis hp lam)

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`,
`WeightedCoordAlg p lam` is nontrivial (`1 ≠ 0`). -/
theorem nontrivial_of_pos {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Nontrivial (WeightedCoordAlg p lam) :=
  let idx₀ : ReducedMonomialIdx p := (0, 0, fun j ↦ ⟨0, hp j.succ.succ⟩)
  ⟨⟨reducedMonomialBasis hp lam idx₀, 0, (reducedMonomialBasis hp lam).ne_zero idx₀⟩⟩

/-- Typeclass wrapper supplying `Nontrivial (WeightedCoordAlg p lam)` under `[Fact (∀ i, 0 < p i)]`
and `[Nontrivial k]`. -/
instance instNontrivialOfFactPos {n : ℕ} {p : Fin (n + 2) → ℕ} [Fact (∀ i, 0 < p i)]
    [Nontrivial k] (lam : Fin n → k) : Nontrivial (WeightedCoordAlg p lam) :=
  nontrivial_of_pos Fact.out lam

end GlobalReducedBasis

end WeightedCoordAlg

end AlgebraicGeometry
