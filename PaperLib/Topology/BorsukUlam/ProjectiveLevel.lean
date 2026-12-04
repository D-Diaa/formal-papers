module

public import PaperLib.Topology.BorsukUlam.ClassicalLevel
public import PaperLib.Topology.BorsukUlam.QuaternionicProjective
public import PaperLib.Topology.BorsukUlam.StolzFormula

import PaperLib.Topology.BorsukUlam.QuaternionicHopf

/-!
# Classical Levels of Odd Real and Quaternionic-Involutive Complex Projective Spaces

This module evaluates the Dai–Lam classical level and colevel
(`PaperLib.Topology.BorsukUlam.classicalLevel`, `PaperLib.Topology.BorsukUlam.classicalColevel`) on
low-dimensional odd real projective spaces $\mathbb{RP}^{2k-1}$
(`PaperLib.Topology.BorsukUlam.RealProjectiveOdd`) and quaternionic-involutive complex projective
spaces $\mathbb{CP}^{2k-1}$ (`PaperLib.Topology.BorsukUlam.ComplexProjectiveQuat`), and
formalizes the statement and initial cases ($k = 0, 1, 2$) of Stolz's projective level theorem
(`PaperLib.Topology.BorsukUlam.StolzLevelTheoremFor`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stolz's level theorem predicate (`PaperLib.Topology.BorsukUlam.StolzLevelTheoremFor`)**:
   states $\mathrm{level}(\mathbb{RP}^{2k-1}) = L_{\mathrm{Stolz}}(k)$, verified unconditionally at
   $k = 0$ ($\mathbb{RP}^{-1} = \emptyset$), $k = 1$ ($\mathbb{RP}^1$), and $k = 2$
   ($\mathbb{RP}^3$).
2. **Equivariant homeomorphism $\mathbb{RP}^1 \cong_{\mathbb{Z}/2\mathbb{Z}} S^1$**: complex
   squaring $z \mapsto z^2$ on $S(\mathbb{C}^1)$ descends to a continuous
   $\mathbb{Z}/2\mathbb{Z}$-equivariant homeomorphism
   `PaperLib.Topology.BorsukUlam.realProjectiveOddOneEquivariantHomeomorphSphereTwo` onto
   `PaperLib.Topology.BorsukUlam.AntipodalSphere 2`, yielding
   `classicalLevel (RealProjectiveOdd 1) = 2` and `classicalColevel (RealProjectiveOdd 1) = 2`.
3. **Quarter-period winding obstruction and exact level of $\mathbb{RP}^3$**: the hemisphere family
   `PaperLib.Topology.BorsukUlam.rpThreeCapLoop` in $S(\mathbb{C}^2)$ satisfies quarter-period
   multiplication by $i$ along its equatorial boundary, ruling out
   $\mathbb{Z}/2\mathbb{Z}$-equivariant
   maps $\mathbb{RP}^3 \to S^1$ and proving `classicalLevel (RealProjectiveOdd 2) = 3` alongside
   the Hopf upper bound.
4. **Exact level and colevel of $\mathbb{CP}^1$ and general Hopf bounds**: mutual equivariant maps
   from `PaperLib.Topology.BorsukUlam.QuaternionicHopf` between `ComplexProjectiveQuat 1` and
   `AntipodalSphere 3` give `classicalLevel (ComplexProjectiveQuat 1) = 3` and
   `classicalColevel (ComplexProjectiveQuat 1) = 3`, while the general quaternionic Hopf map and
   projective quotient map establish upper bounds $\le 3k$.

## Main definitions

* `PaperLib.Topology.BorsukUlam.StolzLevelTheoremFor`: Stolz's projective level equality
  `classicalLevel (RealProjectiveOdd k) = ((stolzLevelFormula k : ℕ) : EReal)`.
* `PaperLib.Topology.BorsukUlam.complexUnitSphereOneSqVec`,
  `PaperLib.Topology.BorsukUlam.realProjectiveOddOneToSphereTwoFun`,
  `PaperLib.Topology.BorsukUlam.realProjectiveOddOneToSphereTwo`,
  `PaperLib.Topology.BorsukUlam.realProjectiveOddOneEquivariantHomeomorphSphereTwo`: explicit
  $\mathbb{Z}/2\mathbb{Z}$-equivariant squaring homeomorphism
  $\mathbb{RP}^1 \simeq_{\mathbb{Z}/2\mathbb{Z}} S^1$.
* `PaperLib.Topology.BorsukUlam.rpThreeCapLoop`: hemisphere loop family in $S(\mathbb{C}^2)$
  connecting $(1, 0)$ to a quarter-period-$i$ equatorial circle.

## Main results

* `PaperLib.Topology.BorsukUlam.natCast_succ_le_classicalLevel_of_isEmpty`,
  `PaperLib.Topology.BorsukUlam.classicalLevel_realProjectiveOdd_two_mul_le_complexProjectiveQuat`,
  `PaperLib.Topology.BorsukUlam.classicalLevel_complexProjectiveQuat_le`,
  `PaperLib.Topology.BorsukUlam.classicalLevel_realProjectiveOdd_two_mul_le`: general equivariant
  lower bounds and Furuta–Kametani projective pushforward inequalities.
* `PaperLib.Topology.BorsukUlam.classicalLevel_realProjectiveOdd_one`,
  `PaperLib.Topology.BorsukUlam.classicalColevel_realProjectiveOdd_one`,
  `PaperLib.Topology.BorsukUlam.stolzLevelTheoremFor_zero`,
  `PaperLib.Topology.BorsukUlam.stolzLevelTheoremFor_one`: exact level/colevel evaluations on
  $\mathbb{RP}^{-1}$ and $\mathbb{RP}^1$.
* `PaperLib.Topology.BorsukUlam.isEmpty_equivariantMap_realProjectiveOdd_two_sphere_two`,
  `PaperLib.Topology.BorsukUlam.classicalLevel_realProjectiveOdd_two`,
  `PaperLib.Topology.BorsukUlam.stolzLevelTheoremFor_two`: quarter-period winding obstruction
  $\mathbb{RP}^3 \not\to_G S^1$ and exact evaluation $\mathrm{level}(\mathbb{RP}^3) = 3$.
* `PaperLib.Topology.BorsukUlam.classicalLevel_complexProjectiveQuat_one`,
  `PaperLib.Topology.BorsukUlam.classicalColevel_complexProjectiveQuat_one`,
  `PaperLib.Topology.BorsukUlam.isEmpty_equivariantMap_complexProjectiveQuat_one_sphere_two`: exact
  $\mathbb{CP}^1$ level and colevel evaluations.

## Implementation notes

`PaperLib.Topology.BorsukUlam.QuaternionicHopf` is imported privately for proofs.

## References

* Z. D. Dai, T. Y. Lam, and C. K. Peng, *Levels in algebra and topology*, Bull. Amer. Math. Soc.
  3(2) (1980), 845–848, doi:10.1090/s0273-0979-1980-14826-0.
* Z. D. Dai and T. Y. Lam, *Levels in algebra and topology*, Comment. Math. Helv. 59(1) (1984),
  376–424, doi:10.1007/bf02566358.
* S. Stolz, *The level of real projective spaces*, Comment. Math. Helv. 64(1) (1989), 661–674,
  doi:10.1007/bf02564700.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN 0-521-79540-0.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Berlin (1987),
  doi:10.1515/9783110858372.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, Springer, Berlin (2008),
  doi:10.1007/978-3-540-76649-0.

## Tags

Borsuk-Ulam, equivariant level, real projective space, complex projective space, Stolz theorem
-/

public section

namespace PaperLib.Topology.BorsukUlam

open unitInterval

/-! ### General classical-level lower bound and Stolz's level theorem predicate -/

section StolzPredicateAndGeneralBounds

/-- Whenever there is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `X` into
`AntipodalSphere n`, every integer in `classicalLevelSet X` is at least `n + 1`, so
`((n + 1 : ℕ) : EReal) ≤ classicalLevel X`. -/
theorem natCast_succ_le_classicalLevel_of_isEmpty {X : Type*} [TopologicalSpace X]
    [SMul (Multiplicative (ZMod 2)) X] {n : ℕ}
    (h : IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) X (AntipodalSphere n))) :
    ((n + 1 : ℕ) : EReal) ≤ classicalLevel X := by
  rw [classicalLevel_def]
  refine le_sInf ?_
  rintro _ ⟨m, _, rfl, ⟨c⟩⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  have hnm : n + 1 ≤ m := by
    by_contra hlt
    exact h.false ((AntipodalSphere.castLe (Nat.le_of_lt_succ (not_le.mp hlt))).comp f)
  exact Nat.cast_le.mpr hnm

/-- `StolzLevelTheoremFor k` states Stolz's theorem at index $k \in \mathbb{N}$: the classical
$\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{RP}^{2k-1}$ (`RealProjectiveOdd k`) equals
`stolzLevelFormula k`. -/
@[expose] def StolzLevelTheoremFor (k : ℕ) : Prop :=
  classicalLevel (RealProjectiveOdd k) = ((stolzLevelFormula k : ℕ) : EReal)

/-- Unfolding characterization of `StolzLevelTheoremFor`. -/
@[simp, grind =]
theorem stolzLevelTheoremFor_iff (k : ℕ) :
    StolzLevelTheoremFor k ↔
      classicalLevel (RealProjectiveOdd k) = ((stolzLevelFormula k : ℕ) : EReal) :=
  Iff.rfl

/-- At $k = 0$, `RealProjectiveOdd 0` is empty and both `classicalLevel (RealProjectiveOdd 0)` and
`stolzLevelFormula 0` equal `1`. -/
theorem stolzLevelTheoremFor_zero : StolzLevelTheoremFor 0 := by
  simp

/-- Projective Furuta–Kametani pushforward on `classicalLevel`: the quotient projection
`realToComplexProjectiveQuatMap k : ℝP^{4k-1} →_G ℂP^{2k-1}` gives
`classicalLevel (RealProjectiveOdd (2 * k)) ≤ classicalLevel (ComplexProjectiveQuat k)`. -/
theorem classicalLevel_realProjectiveOdd_two_mul_le_complexProjectiveQuat (k : ℕ) :
    classicalLevel (RealProjectiveOdd (2 * k)) ≤ classicalLevel (ComplexProjectiveQuat k) :=
  classicalLevel_le_of_equivariantMap (realToComplexProjectiveQuatMap k)

/-- Projective pushforward on `classicalColevel` along `realToComplexProjectiveQuatMap k`. -/
theorem classicalColevel_realProjectiveOdd_two_mul_le_complexProjectiveQuat (k : ℕ) :
    classicalColevel (RealProjectiveOdd (2 * k)) ≤ classicalColevel (ComplexProjectiveQuat k) :=
  classicalColevel_le_of_equivariantMap (realToComplexProjectiveQuatMap k)

/-- For every $k \ge 1$, the quaternionic Hopf map `complexProjectiveQuatToSphere k` bounds
`classicalLevel (ComplexProjectiveQuat k)` above by `3 * k`. -/
theorem classicalLevel_complexProjectiveQuat_le (k : ℕ) (hk : 1 ≤ k) :
    classicalLevel (ComplexProjectiveQuat k) ≤ ((3 * k : ℕ) : EReal) :=
  (classicalLevel_le_natCast_iff (ComplexProjectiveQuat k) (by omega)).mpr
    ⟨complexProjectiveQuatToSphere k⟩

/-- For every $k \ge 1$, composing `realToComplexProjectiveQuatMap k` with
`complexProjectiveQuatToSphere k` bounds `classicalLevel (RealProjectiveOdd (2 * k))` above by
`3 * k`. -/
theorem classicalLevel_realProjectiveOdd_two_mul_le (k : ℕ) (hk : 1 ≤ k) :
    classicalLevel (RealProjectiveOdd (2 * k)) ≤ ((3 * k : ℕ) : EReal) :=
  (classicalLevel_realProjectiveOdd_two_mul_le_complexProjectiveQuat k).trans
    (classicalLevel_complexProjectiveQuat_le k hk)

end StolzPredicateAndGeneralBounds

/-! ### Equivariant homeomorphism $\mathbb{RP}^1 \cong_{\mathbb{Z}/2\mathbb{Z}} S^1$ and $k = 1$ -/

section RealProjectiveOddOne

/-- Complex squaring map $S(\mathbb{C}^1) \to S^1 \subset \mathbb{R}^2$ sending $z$ to
$(\mathrm{Re}(z_0^2), \mathrm{Im}(z_0^2))$. -/
@[expose] noncomputable def complexUnitSphereOneSqVec (z : ComplexUnitSphere 1)
  : AntipodalSphere 2 :=
  ⟨AntipodalSphere.euclideanCons ((z.1 0) ^ 2).re
    (AntipodalSphere.euclideanCons ((z.1 0) ^ 2).im 0), by
    have hnorm : Complex.normSq ((z.1 0) ^ 2) = 1 := by
      have hz := z.sum_normSq
      rw [Fin.sum_univ_one] at hz
      rw [sq, map_mul, hz, mul_one]
    rw [AntipodalSphere.mem_sphere_iff_sum_sq, AntipodalSphere.sum_sq_euclideanCons,
      AntipodalSphere.sum_sq_euclideanCons]
    simpa [Complex.normSq_apply, sq] using hnorm⟩

lemma complexUnitSphereOneSqVec_def (z : ComplexUnitSphere 1) :
    (complexUnitSphereOneSqVec z).1 =
      AntipodalSphere.euclideanCons ((z.1 0) ^ 2).re
        (AntipodalSphere.euclideanCons ((z.1 0) ^ 2).im 0) := rfl

@[simp, grind =]
lemma complexUnitSphereOneSqVec_apply_zero (z : ComplexUnitSphere 1) :
    (complexUnitSphereOneSqVec z).1 0 = ((z.1 0) ^ 2).re := rfl

@[simp, grind =]
lemma complexUnitSphereOneSqVec_apply_one (z : ComplexUnitSphere 1) :
    (complexUnitSphereOneSqVec z).1 1 = ((z.1 0) ^ 2).im := rfl

@[simp, grind =]
lemma sphereOneToComplex_complexUnitSphereOneSqVec (z : ComplexUnitSphere 1) :
    sphereOneToComplex (complexUnitSphereOneSqVec z) = (z.1 0) ^ 2 := by
  apply Complex.ext <;> rfl

/-- Continuity of `complexUnitSphereOneSqVec`. -/
theorem continuous_complexUnitSphereOneSqVec : Continuous complexUnitSphereOneSqVec := by
  have hsq : Continuous (fun z : ComplexUnitSphere 1 ↦ (z.1 0) ^ 2) :=
    (ComplexUnitSphere.continuous_apply 0).pow 2
  refine Continuous.subtype_mk ?_ _
  exact AntipodalSphere.continuous_euclideanCons (Complex.continuous_re.comp hsq)
    (AntipodalSphere.continuous_euclideanCons (Complex.continuous_im.comp hsq) continuous_const)

/-- `complexUnitSphereOneSqVec` is invariant under antipodal negation $-z$. -/
@[simp, grind =]
theorem complexUnitSphereOneSqVec_neg (z : ComplexUnitSphere 1) :
    complexUnitSphereOneSqVec (-z) = complexUnitSphereOneSqVec z := by
  ext i
  fin_cases i <;> simp

/-- `complexUnitSphereOneSqVec` intertwines `ComplexUnitSphere.mulI` with the antipodal generator on
`AntipodalSphere 2`. -/
@[simp, grind =]
theorem complexUnitSphereOneSqVec_mulI (z : ComplexUnitSphere 1) :
    complexUnitSphereOneSqVec (ComplexUnitSphere.mulI z) =
      Multiplicative.ofAdd (1 : ZMod 2) • complexUnitSphereOneSqVec z := by
  have hsq : (Complex.I * z.1 0) ^ 2 = -(z.1 0) ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  ext i
  fin_cases i <;> simp [hsq]

/-- Quotient descent of `complexUnitSphereOneSqVec` to `RealProjectiveOdd 1 → AntipodalSphere 2`. -/
@[expose] noncomputable def realProjectiveOddOneToSphereTwoFun : RealProjectiveOdd 1 →
  AntipodalSphere 2 :=
  Quotient.lift complexUnitSphereOneSqVec (by rintro z w (rfl | rfl) <;> simp)

@[simp, grind =]
theorem realProjectiveOddOneToSphereTwoFun_mk (z : ComplexUnitSphere 1) :
    realProjectiveOddOneToSphereTwoFun (RealProjectiveOdd.mk z) = complexUnitSphereOneSqVec z :=
  rfl

/-- Continuity of `realProjectiveOddOneToSphereTwoFun`. -/
theorem continuous_realProjectiveOddOneToSphereTwoFun :
    Continuous realProjectiveOddOneToSphereTwoFun :=
  RealProjectiveOdd.isQuotientMap_mk.continuous_iff.mpr continuous_complexUnitSphereOneSqVec

/-- `realProjectiveOddOneToSphereTwoFun` is `Multiplicative (ZMod 2)`-equivariant. -/
theorem realProjectiveOddOneToSphereTwoFun_smul (g : Multiplicative (ZMod 2))
    (x : RealProjectiveOdd 1) :
    realProjectiveOddOneToSphereTwoFun (g • x) = g • realProjectiveOddOneToSphereTwoFun x := by
  induction x using RealProjectiveOdd.ind with
  | _ z =>
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · rw [eq_ofAdd_one_of_ne_one hg, RealProjectiveOdd.gen_smul, RealProjectiveOdd.involution_mk,
        realProjectiveOddOneToSphereTwoFun_mk, complexUnitSphereOneSqVec_mulI,
        realProjectiveOddOneToSphereTwoFun_mk]

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant squaring map $\mathbb{RP}^1 \to S^1$. -/
@[expose] noncomputable def realProjectiveOddOneToSphereTwo :
    EquivariantMap (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) (AntipodalSphere 2) where
  toContinuousMap :=
    ⟨realProjectiveOddOneToSphereTwoFun, continuous_realProjectiveOddOneToSphereTwoFun⟩
  map_smul' := realProjectiveOddOneToSphereTwoFun_smul

@[simp, grind =]
theorem realProjectiveOddOneToSphereTwo_apply (x : RealProjectiveOdd 1) :
    realProjectiveOddOneToSphereTwo x = realProjectiveOddOneToSphereTwoFun x := rfl

/-- Bijectivity of `realProjectiveOddOneToSphereTwoFun` from `RealProjectiveOdd 1` to
`AntipodalSphere 2`. -/
theorem bijective_realProjectiveOddOneToSphereTwoFun :
    Function.Bijective realProjectiveOddOneToSphereTwoFun := by
  constructor
  · intro x₁ x₂ h
    induction x₁ using RealProjectiveOdd.ind with
    | _ z₁ =>
      induction x₂ using RealProjectiveOdd.ind with
      | _ z₂ =>
        have hc : (z₁.1 0) ^ 2 = (z₂.1 0) ^ 2 := by
          simpa using congrArg sphereOneToComplex h
        rw [RealProjectiveOdd.mk_eq_mk_iff]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h0 | h0
        · left; ext j; rw [Subsingleton.elim j 0]; exact h0
        · right; ext j; rw [Subsingleton.elim j 0, ComplexUnitSphere.neg_apply]; exact h0
  · intro y
    let w : ℂ := sphereOneToComplex y
    let u : ℂ := Complex.exp (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg w / 2)
    let z : ComplexUnitSphere 1 :=
      ⟨fun _ ↦ u, by simp [Complex.normSq_eq_norm_sq, hu_norm]⟩
    have hu_sq : u ^ 2 = w := by
      rw [← Complex.exp_nat_mul]
      have hexp : ((2 : ℕ) : ℂ) * (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I) =
          (Complex.arg w : ℂ) * Complex.I := by push_cast; ring
      rw [hexp]
      exact exp_arg_mul_I_of_norm_eq_one (norm_sphereOneToComplex y)
    refine ⟨RealProjectiveOdd.mk z, ?_⟩
    rw [realProjectiveOddOneToSphereTwoFun_mk]
    have hval : sphereOneToComplex (complexUnitSphereOneSqVec z) = sphereOneToComplex y := by
      rw [sphereOneToComplex_complexUnitSphereOneSqVec]
      exact hu_sq
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using congrArg Complex.re hval
    · rw [Subsingleton.elim k 0]
      simpa using congrArg Complex.im hval

/-- Bundled $\mathbb{Z}/2\mathbb{Z}$-equivariant homeomorphism
$\mathbb{RP}^1 \simeq_{\mathbb{Z}/2\mathbb{Z}} S^1$ induced by complex squaring on the compact
Hausdorff quotient `RealProjectiveOdd 1`. -/
@[expose] noncomputable def realProjectiveOddOneEquivariantHomeomorphSphereTwo :
    EquivariantHomeomorph (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) (AntipodalSphere 2) where
  toHomeomorph :=
    continuous_realProjectiveOddOneToSphereTwoFun.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective realProjectiveOddOneToSphereTwoFun
        bijective_realProjectiveOddOneToSphereTwoFun)
  map_smul' := realProjectiveOddOneToSphereTwoFun_smul

@[simp, grind =]
theorem realProjectiveOddOneEquivariantHomeomorphSphereTwo_apply (x : RealProjectiveOdd 1) :
    realProjectiveOddOneEquivariantHomeomorphSphereTwo x = realProjectiveOddOneToSphereTwoFun x :=
  rfl

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `RealProjectiveOdd 1`
($\mathbb{RP}^1$) to `AntipodalSphere 1` ($S^0$). -/
theorem isEmpty_equivariantMap_realProjectiveOdd_one_sphere_one :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) (RealProjectiveOdd 1) (AntipodalSphere 1)) :=
  ⟨fun f ↦ (AntipodalSphere.borsukUlamFor_one).false
    (f.comp realProjectiveOddOneEquivariantHomeomorphSphereTwo.symm.toEquivariantMap)⟩

/-- Exact Dai–Lam classical level of $\mathbb{RP}^1$: `classicalLevel (RealProjectiveOdd 1) = 2`. -/
@[simp, grind =]
theorem classicalLevel_realProjectiveOdd_one : classicalLevel (RealProjectiveOdd 1) = 2 :=
  (classicalLevel_eq_of_equivariantMap
    realProjectiveOddOneEquivariantHomeomorphSphereTwo.toEquivariantMap
    realProjectiveOddOneEquivariantHomeomorphSphereTwo.symm.toEquivariantMap).trans
    classicalLevel_antipodalSphere_two

/-- Exact Dai–Lam classical colevel of $\mathbb{RP}^1$:
`classicalColevel (RealProjectiveOdd 1) = 2`. -/
@[simp, grind =]
theorem classicalColevel_realProjectiveOdd_one : classicalColevel (RealProjectiveOdd 1) = 2 :=
  (classicalColevel_eq_of_equivariantMap
    realProjectiveOddOneEquivariantHomeomorphSphereTwo.toEquivariantMap
    realProjectiveOddOneEquivariantHomeomorphSphereTwo.symm.toEquivariantMap).trans
    (by simp)

/-- Stolz's level theorem holds unconditionally at $k = 1$ ($\mathbb{RP}^1$). -/
theorem stolzLevelTheoremFor_one : StolzLevelTheoremFor 1 := by
  simp

end RealProjectiveOddOne

/-! ### Quarter-period winding obstruction on $\mathbb{RP}^3$ and evaluations on $\mathbb{CP}^1$ -/

section RealProjectiveOddTwoAndComplexProjectiveOne

/-- Hemisphere loop family `I → ℝ → ComplexUnitSphere 2` sending `(t, s)` to
`(\cos(t\pi/2), \sin(t\pi/2) e^{is}) \in S(\mathbb{C}^2)`, connecting `(1, 0)` at
`t = 0` to the quarter-period-$i$ equatorial circle `(0, e^{is})` at `t = 1`. -/
@[expose] noncomputable def rpThreeCapLoop (t : I) (s : ℝ) : ComplexUnitSphere 2 :=
  ⟨fun j ↦ if j = 0 then ((Real.cos ((t : ℝ) * (Real.pi / 2)) : ℝ) : ℂ)
      else ((Real.sin ((t : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I), by
    rw [Fin.sum_univ_two]
    have hexp : Complex.normSq (Complex.exp ((s : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, map_mul, hexp, mul_one,
      Complex.normSq_ofReal, ← sq]
    exact Real.cos_sq_add_sin_sq ((t : ℝ) * (Real.pi / 2))⟩

@[simp, grind =]
theorem rpThreeCapLoop_apply_zero (t : I) (s : ℝ) :
    (rpThreeCapLoop t s).1 0 = ((Real.cos ((t : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem rpThreeCapLoop_apply_one (t : I) (s : ℝ) :
    (rpThreeCapLoop t s).1 1 =
      ((Real.sin ((t : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := rfl

/-- Joint continuity of `Function.uncurry rpThreeCapLoop` on `I × ℝ`. -/
theorem continuous_rpThreeCapLoop : Continuous (Function.uncurry rpThreeCapLoop) := by
  have hθ : Continuous (fun p : I × ℝ ↦ (p.1 : ℝ) * (Real.pi / 2)) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have h0 : Continuous (fun p : I × ℝ ↦ ((Real.cos ((p.1 : ℝ) * (Real.pi / 2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have h1 : Continuous (fun p : I × ℝ ↦
      ((Real.sin ((p.1 : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  fin_cases j
  · simpa using h0
  · simpa using h1

/-- At `t = 0`, `rpThreeCapLoop 0 s` is independent of `s`. -/
theorem rpThreeCapLoop_zero (s : ℝ) : rpThreeCapLoop 0 s = rpThreeCapLoop 0 0 := by
  ext j
  fin_cases j <;> simp

/-- `rpThreeCapLoop t` has period `2 * Real.pi` in `s`. -/
theorem rpThreeCapLoop_two_pi (t : I) : rpThreeCapLoop t (2 * Real.pi) = rpThreeCapLoop t 0 := by
  ext j
  refine Fin.cases rfl (fun k ↦ ?_) j
  rw [Subsingleton.elim k 0, show (0 : Fin 1).succ = 1 from rfl,
    rpThreeCapLoop_apply_one, rpThreeCapLoop_apply_one]
  push_cast
  rw [Complex.exp_two_pi_mul_I]
  simp

/-- At `t = 1`, shifting `s` by `Real.pi / 2` multiplies `rpThreeCapLoop 1 s` coordinatewise by
`Complex.I`. -/
theorem rpThreeCapLoop_one_add_half_pi (s : ℝ) :
    rpThreeCapLoop 1 (s + Real.pi / 2) = ComplexUnitSphere.mulI (rpThreeCapLoop 1 s) := by
  have hexp : Complex.exp (((s + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hpi2 : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; rfl
    rw [hpi2, Complex.exp_pi_div_two_mul_I, mul_comm]
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [Real.cos_pi_div_two]
  · rw [Subsingleton.elim k 0, show (0 : Fin 1).succ = 1 from rfl,
      rpThreeCapLoop_apply_one, ComplexUnitSphere.mulI_apply, rpThreeCapLoop_apply_one, hexp]
    simp [Real.sin_pi_div_two]

/-- Quarter-period discrete winding obstruction on $\mathbb{RP}^3$: there is no
$\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `RealProjectiveOdd 2` to
`AntipodalSphere 2` ($S^1$). -/
theorem isEmpty_equivariantMap_realProjectiveOdd_two_sphere_two :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) (RealProjectiveOdd 2) (AntipodalSphere 2)) :=
  ⟨fun f ↦ by
    let z : I → ℝ → ℂ :=
      fun t s ↦ sphereOneToComplex (f (RealProjectiveOdd.mk (rpThreeCapLoop t s)))
    have hz_cont : Continuous (Function.uncurry z) :=
      continuous_sphereOneToComplex.comp
        (f.continuous.comp (RealProjectiveOdd.continuous_mk.comp continuous_rpThreeCapLoop))
    have hz_norm : ∀ t s, ‖z t s‖ = 1 :=
      fun t s ↦ norm_sphereOneToComplex _
    have hz_period : ∀ t, z t (2 * Real.pi) = z t 0 := fun t ↦ by
      dsimp [z]; rw [rpThreeCapLoop_two_pi]
    have hz_zero : ∀ s, z 0 s = z 0 0 := fun s ↦ by
      dsimp [z]; rw [rpThreeCapLoop_zero]
    have hz_quarter : ∀ s, z 1 (s + Real.pi / 2) = -z 1 s := fun s ↦ by
      dsimp [z]
      rw [rpThreeCapLoop_one_add_half_pi, ← RealProjectiveOdd.involution_mk,
        ← RealProjectiveOdd.gen_smul, f.map_smul, sphereOneToComplex_gen_smul]
    exact no_continuous_family_const_to_quarterPeriod_neg z hz_cont hz_norm hz_period hz_zero
      hz_quarter⟩

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `RealProjectiveOdd 2`
($\mathbb{RP}^3$) to `AntipodalSphere 1` ($S^0$). -/
theorem isEmpty_equivariantMap_realProjectiveOdd_two_sphere_one :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) (RealProjectiveOdd 2) (AntipodalSphere 1)) :=
  ⟨fun f ↦ isEmpty_equivariantMap_realProjectiveOdd_two_sphere_two.false
    ((AntipodalSphere.castLe (by decide : 1 ≤ 2)).comp f)⟩

/-- Exact Dai–Lam classical level of $\mathbb{RP}^3$: `classicalLevel (RealProjectiveOdd 2) = 3`. -/
@[simp, grind =]
theorem classicalLevel_realProjectiveOdd_two : classicalLevel (RealProjectiveOdd 2) = 3 := by
  apply le_antisymm
  · simpa using classicalLevel_realProjectiveOdd_two_mul_le 1 le_rfl
  · simpa using
      natCast_succ_le_classicalLevel_of_isEmpty
        isEmpty_equivariantMap_realProjectiveOdd_two_sphere_two

/-- Stolz's level theorem holds unconditionally at $k = 2$ ($\mathbb{RP}^3$). -/
theorem stolzLevelTheoremFor_two : StolzLevelTheoremFor 2 := by
  simp

/-- Exact Dai–Lam classical level of $\mathbb{CP}^1$:
`classicalLevel (ComplexProjectiveQuat 1) = 3`. -/
@[simp, grind =]
theorem classicalLevel_complexProjectiveQuat_one : classicalLevel (ComplexProjectiveQuat 1) = 3 :=
  (classicalLevel_eq_of_equivariantMap hopfEquivariantMap hopfInverseEquivariantMap).trans
    (by simp)

/-- Exact Dai–Lam classical colevel of $\mathbb{CP}^1$:
`classicalColevel (ComplexProjectiveQuat 1) = 3`. -/
@[simp, grind =]
theorem classicalColevel_complexProjectiveQuat_one :
    classicalColevel (ComplexProjectiveQuat 1) = 3 :=
  (classicalColevel_eq_of_equivariantMap hopfEquivariantMap hopfInverseEquivariantMap).trans
    (by simp)

/-- There is no $\mathbb{Z}/2\mathbb{Z}$-equivariant continuous map from `ComplexProjectiveQuat 1`
($\mathbb{CP}^1$) to `AntipodalSphere 2` ($S^1$). -/
theorem isEmpty_equivariantMap_complexProjectiveQuat_one_sphere_two :
    IsEmpty
      (EquivariantMap (Multiplicative (ZMod 2)) (ComplexProjectiveQuat 1) (AntipodalSphere 2)) :=
  ⟨fun f ↦ (borsukUlamFor 2).false (f.comp hopfInverseEquivariantMap)⟩

end RealProjectiveOddTwoAndComplexProjectiveOne

end PaperLib.Topology.BorsukUlam
