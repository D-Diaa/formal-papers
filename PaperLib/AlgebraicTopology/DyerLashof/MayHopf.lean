module

public import PaperLib.AlgebraicTopology.DyerLashof.AllowableBasis
public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic

import PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald
import Mathlib.Algebra.CharP.Frobenius

/-!
# Allowable Basis Theorem and May's Length-Graded Dyer–Lashof Bialgebra
Following Priddy and May, this module establishes the allowable monomial basis theorems for the
untruncated Kudo–Araki algebra $\mathcal{R}_{\mathrm{KA}}$ and May's Dyer–Lashof algebra
$\mathcal{R}$, and constructs the cocommutative length-graded $\mathbb{Z}/2\mathbb{Z}$-bialgebra
structure $\mathcal{R} = \bigoplus_{k \ge 0} \mathcal{R}[k]$ via Cartan comultiplication.

## Main declarations

- `AllowableWord`, `kudoArakiQuotBasis`, `kudoArakiQuotLinearEquivFinsupp`,
  `linearIndependent_mayWord_allowableBasisIndex`, `mayAlgebraBasis`,
  `mayAlgebraLinearEquivFinsupp`: allowable monomial bases and finitely-supported coordinate
  equivalences for $\mathcal{R}_{\mathrm{KA}}$ and $\mathcal{R}$.
- `mayCounitAlgHom`, `mayComulAlgHom`, `instBialgebraDyerLashofAlgebra`,
  `instIsCocommDyerLashofAlgebra`, `mayLengthSubmodule`, `mayLengthSubcoalgebra`,
  `isInternal_mayLengthSubmodule`: cocommutative bialgebra structure and internal subcoalgebra
  decomposition $\mathcal{R} = \bigoplus_{k \ge 0} \mathcal{R}[k]$
  (in `namespace AlgebraicTopology`).
-/

@[expose] public section
open scoped TensorProduct
namespace AlgebraicTopology
section AllowableBasisTheorem
/-- The type of $2$-allowable multi-indices $I \in \mathrm{List}(\mathbb{N})$. -/
abbrev AllowableWord : Type := {I : List ℕ // IsAllowableMultiIndex 2 I}

/-- `AlgebraicTopology.AllowableWord` is nontrivial, witnessed by `[]` and `[0]`. -/
instance instNontrivialAllowableWord : Nontrivial AllowableWord :=
  ⟨⟨[], isAllowableMultiIndex_nil 2⟩, ⟨[0], isAllowableMultiIndex_singleton 2 0⟩, by simp⟩

private noncomputable def shiftStep (k M s : ℕ) :
    Module.End (ZMod 2) (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) :=
  Finsupp.lsum (ZMod 2) fun md : ℕ × ℕ ↦ if md.1 < k ∧ md.2 + s < M then
    (Finsupp.lsingle (md.1 + 1, md.2 + s)).comp (mvSteenrodSq (2 ^ md.1 * M - s)) else 0

private lemma shiftStep_single (k M s m d : ℕ) (P : MvPolynomial ℕ (ZMod 2)) :
    shiftStep k M s (Finsupp.single (m, d) P) = if m < k ∧ d + s < M then
      Finsupp.single (m + 1, d + s) (mvSteenrodSq (2 ^ m * M - s) P) else 0 := by
  rw [shiftStep, Finsupp.lsum_single]; split_ifs <;> simp

private lemma shiftStep_adem (k M : ℕ) {r s : ℕ} (hrs : 2 * s < r)
    (x : ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) :
    shiftStep k M r (shiftStep k M s x) = ∑ j ∈ Finset.range (r + s + 1),
      kudoArakiCoeff r s j • shiftStep k M (r + s - j) (shiftStep k M j x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv => simp only [map_add, ihu, ihv, smul_add, Finset.sum_add_distrib]
  | single md P =>
    obtain ⟨m, d⟩ := md; by_cases hcond : m + 1 < k ∧ d + s + r < M
    · have hm1 : m < k := by omega
      have hM' : r + s < 2 ^ m * M := by
        have := Nat.mul_le_mul_right M (Nat.one_le_two_pow (n := m)); omega
      have hpow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
      rw [shiftStep_single, ite_eq_left ⟨hm1, by omega⟩, shiftStep_single, ite_eq_left hcond, hpow,
        mvSteenrodSq_sub_eq_sum_kudoArakiCoeff hrs hM' P,
        ← Finsupp.lsingle_apply (R := ZMod 2), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r s j = 0
      · simp [hj0]
      · have hj_sum := add_sub_add_of_kudoArakiCoeff_ne_zero hj0
        rw [map_smul, Finsupp.lsingle_apply, shiftStep_single, ite_eq_left ⟨hm1, by omega⟩,
          shiftStep_single, ite_eq_left ⟨hcond.1, by omega⟩, hpow,
          (by omega : d + j + (r + s - j) = d + s + r)]
    · have hzero : ∀ a b, a + b = r + s →
          shiftStep k M a (shiftStep k M b (Finsupp.single (m, d) P)) = 0 := fun a b hab ↦ by
        rw [shiftStep_single]; split_ifs <;> [rw [shiftStep_single, ite_eq_right (by omega)]; rfl]
      rw [hzero r s (by omega)]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r s j = 0
      · simp [hj0]
      · rw [hzero _ _ (add_sub_add_of_kudoArakiCoeff_ne_zero hj0), smul_zero]

private lemma foldr_shiftStep_zero (k M : ℕ) (hM : 0 < M) (W : List ℕ)
    (P : MvPolynomial ℕ (ZMod 2)) :
    W.foldr (fun s acc ↦ shiftStep k M s acc) (Finsupp.single (0, 0) P) =
      if W.length ≤ k ∧ multiIndexDegree W < M then
        Finsupp.single (W.length, multiIndexDegree W) (mvSteenrodWord (dyadicShiftWord M W) P)
      else 0 := by
  induction W with
  | nil => simp [hM]
  | cons s W' ih =>
    rw [List.foldr_cons, ih]; split_ifs with h1 h2 h2'
    · rw [shiftStep_single, ite_eq_left ⟨by rw [List.length_cons] at h2; omega,
        by rw [multiIndexDegree_cons] at h2; omega⟩, List.length_cons, multiIndexDegree_cons,
        add_comm (multiIndexDegree W') s, dyadicShiftWord_cons, mvSteenrodWord_cons_apply]
    · rw [shiftStep_single, ite_eq_right (by
        rw [List.length_cons, multiIndexDegree_cons] at h2; omega)]
    · exfalso; rw [List.length_cons, multiIndexDegree_cons] at h2'; omega
    · simp

@[instance_reducible]
private noncomputable def shiftModKudoArakiOps (k M : ℕ) :
    KudoArakiOps (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) where kudoArakiQ := shiftStep k M

private noncomputable def kudoArakiQuotShiftProj (k D M : ℕ) :
    KudoArakiQuot →ₗ[ZMod 2] Module.End (ZMod 2) (MvPolynomial ℕ (ZMod 2)) := by
  let _ : KudoArakiOps (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) := shiftModKudoArakiOps k M
  have _ : IsKudoArakiModule (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) := ⟨shiftStep_adem k M⟩
  let φ := kudoArakiQuotLiftEnd (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2))
  exact { toFun := fun x ↦ (Finsupp.lapply (k, D)).comp ((φ x).comp (Finsupp.lsingle (0, 0)))
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }

private lemma kudoArakiQuotShiftProj_word (k D M : ℕ) (hDM : D < M) (W : List ℕ) :
    kudoArakiQuotShiftProj k D M (kudoArakiQuotWord W) =
      if W.length = k ∧ multiIndexDegree W = D then
        mvSteenrodWord (dyadicShiftWord M W)
      else 0 := by
  let _ : KudoArakiOps (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) := shiftModKudoArakiOps k M
  have _ : IsKudoArakiModule (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) := ⟨shiftStep_adem k M⟩
  refine LinearMap.ext fun P ↦ ?_
  change (kudoArakiQuotLiftEnd (ℕ × ℕ →₀ MvPolynomial ℕ (ZMod 2)) (kudoArakiQuotWord W)
    (Finsupp.single (0, 0) P)) (k, D) = _
  rw [kudoArakiQuotLiftEnd_word_apply]
  change (W.foldr (fun s acc ↦ shiftStep k M s acc) (Finsupp.single (0, 0) P)) (k, D) = _
  rw [foldr_shiftStep_zero k M (by omega) W P]
  by_cases heq : W.length = k ∧ multiIndexDegree W = D
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left heq, heq.1, heq.2, Finsupp.single_eq_same]
  · split_ifs with hle <;>
      [exact (Finsupp.single_eq_of_ne (by intro h; cases h; exact heq ⟨rfl, rfl⟩)); rfl]

/-- The $2$-allowable words $\{q_W \mid W \in \mathrm{AllowableWord}\}$ in
$\mathcal{R}_{\mathrm{KA}}$ are $\mathbb{Z}/2\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_kudoArakiQuotWord_allowableWord :
    LinearIndependent (ZMod 2) (fun W : AllowableWord ↦ kudoArakiQuotWord W.1) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum W₀ hW₀
  let k : ℕ := W₀.1.length; let D : ℕ := multiIndexDegree W₀.1; let M : ℕ := D + 1
  let s_kD := s.filter fun W : AllowableWord ↦ W.1.length = k ∧ multiIndexDegree W.1 = D
  have himg := congrArg (kudoArakiQuotShiftProj k D M) hsum; rw [map_zero, map_sum] at himg
  have hfilt : ∑ W ∈ s_kD, g W • mvSteenrodWord (σ := ℕ) (dyadicShiftWord M W.1) = 0 := by
    rw [← himg, Finset.sum_filter]; refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [map_smul, kudoArakiQuotShiftProj_word k D M (Nat.lt_succ_self D)]; split_ifs <;> simp
  let emb : {W // W ∈ s_kD} ↪ AdmissibleChainWord k :=
    { toFun := fun W ↦ ⟨dyadicShiftWord M W.1.1,
        (length_dyadicShiftWord M W.1.1).trans (Finset.mem_filter.mp W.2).2.1,
        (isAllowableMultiIndex_two_iff_dyadicShiftWord_isChain
          (hasDyadicShiftBound_of_multiIndexDegree_le
            (by rw [(Finset.mem_filter.mp W.2).2.2]; omega))).mp W.1.2⟩
      inj' := fun W₁ W₂ h ↦ Subtype.ext <| Subtype.ext <| by
        have hval : dyadicShiftWord M W₁.1.1 = dyadicShiftWord M W₂.1.1 := congrArg Subtype.val h
        have hb₁ := hasDyadicShiftBound_of_multiIndexDegree_le (M := M)
          (by rw [(Finset.mem_filter.mp W₁.2).2.2]; omega)
        have hb₂ := hasDyadicShiftBound_of_multiIndexDegree_le (M := M)
          (by rw [(Finset.mem_filter.mp W₂.2).2.2]; omega)
        rw [← dyadicShiftWord_dyadicShiftWord hb₁, hval, dyadicShiftWord_dyadicShiftWord hb₂] }
  have hsum_sub : ∑ W : {W // W ∈ s_kD}, g W.1 • mvSteenrodWord (σ := ℕ) (emb W).1 = 0 := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach s_kD] at *; exact hfilt
  have hli := (linearIndependent_mvSteenrodWord k).comp emb emb.injective
  exact linearIndependent_iff'.mp hli Finset.univ (fun W ↦ g W.1) hsum_sub
    ⟨W₀, Finset.mem_filter.mpr ⟨hW₀, rfl, rfl⟩⟩ (Finset.mem_univ _)

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-basis of the untruncated Kudo–Araki algebra
$\mathcal{R}_{\mathrm{KA}}$ indexed by $2$-allowable words. -/
noncomputable def kudoArakiQuotBasis : Module.Basis AllowableWord (ZMod 2) KudoArakiQuot :=
  Module.Basis.mk linearIndependent_kudoArakiQuotWord_allowableWord <| by
    rw [← span_allowable_kudoArakiQuot_eq_top]; refine Submodule.span_mono ?_
    rintro _ ⟨W, hW, rfl⟩; exact ⟨⟨W, hW⟩, rfl⟩

/-- Evaluation of `kudoArakiQuotBasis` on an allowable word `W`. -/
@[simp, grind =] theorem kudoArakiQuotBasis_apply (W : AllowableWord) :
    kudoArakiQuotBasis W = kudoArakiQuotWord W.1 :=
  Module.Basis.mk_apply linearIndependent_kudoArakiQuotWord_allowableWord _ W

/-- Coordinate representation of `kudoArakiQuotWord W.1` in `kudoArakiQuotBasis`. -/
@[simp, grind =] theorem kudoArakiQuotBasis_repr_word (W : AllowableWord) :
    kudoArakiQuotBasis.repr (kudoArakiQuotWord W.1) = Finsupp.single W 1 := by
  rw [← kudoArakiQuotBasis_apply, Module.Basis.repr_self]

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-linear coordinate isomorphism
$\mathcal{R}_{\mathrm{KA}} \simeq_{\mathbb{Z}/2\mathbb{Z}} (\mathrm{AllowableWord} \to_0
\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def kudoArakiQuotLinearEquivFinsupp :
    KudoArakiQuot ≃ₗ[ZMod 2] (AllowableWord →₀ ZMod 2) := kudoArakiQuotBasis.repr

/-- Definitional unfolding of `kudoArakiQuotLinearEquivFinsupp` as `kudoArakiQuotBasis.repr`. -/
lemma kudoArakiQuotLinearEquivFinsupp_def :
    kudoArakiQuotLinearEquivFinsupp = kudoArakiQuotBasis.repr := rfl

/-- `kudoArakiQuotLinearEquivFinsupp` sends `kudoArakiQuotWord W.1` to `Finsupp.single W 1`. -/
@[simp, grind =] theorem kudoArakiQuotLinearEquivFinsupp_word (W : AllowableWord) :
    kudoArakiQuotLinearEquivFinsupp (kudoArakiQuotWord W.1) = Finsupp.single W 1 :=
  kudoArakiQuotBasis_repr_word W

/-- Inverse evaluation of `kudoArakiQuotLinearEquivFinsupp` on a single basis vector. -/
@[simp, grind =] theorem kudoArakiQuotLinearEquivFinsupp_symm_single (W : AllowableWord)
    (c : ZMod 2) :
    kudoArakiQuotLinearEquivFinsupp.symm (Finsupp.single W c) = c • kudoArakiQuotWord W.1 := by
  rw [kudoArakiQuotLinearEquivFinsupp_def, Module.Basis.repr_symm_single,
    kudoArakiQuotBasis_apply]

/-- The allowable words of nonnegative excess $\{Q^I \mid I \in \mathcal{B}_{\mathcal{R}}\}$ in
May's Dyer–Lashof algebra $\mathcal{R}$ are $\mathbb{Z}/2\mathbb{Z}$-linearly independent. -/
theorem linearIndependent_mayWord_allowableBasisIndex :
    LinearIndependent (ZMod 2) (fun I : AllowableBasisIndex ↦ mayWord I.1) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum I₀ hI₀
  have hquot : Ideal.Quotient.mk negExcessIdeal (∑ I ∈ s, g I • kudoArakiQuotWord I.1) = 0 := by
    have h1 := congrArg kudoArakiQuotNegExcessAlgEquiv.symm.toLinearMap hsum
    rw [map_zero, map_sum] at h1; rw [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2), map_sum, ← h1]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [map_smul, map_smul, AlgEquiv.toLinearMap_apply,
        kudoArakiQuotNegExcessAlgEquiv_symm_mayWord, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_negExcessIdeal_iff] at hquot
  let NegWord : Type := {W : AllowableWord // ¬ HasAllowableExcessGe 0 W.1}
  have hmem : ∑ I ∈ s, g I • kudoArakiQuotWord I.1 ∈
      Submodule.span (ZMod 2) (Set.range fun W : NegWord ↦ kudoArakiQuotBasis W.1) := by
    refine Submodule.span_mono ?_ hquot
    rintro _ ⟨W, hall, hneg, rfl⟩; exact ⟨⟨⟨W, hall⟩, hneg⟩, kudoArakiQuotBasis_apply ⟨W, hall⟩⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem; obtain ⟨c, hc⟩ := hmem
  let W₀ : AllowableWord := ⟨I₀.1, I₀.2.1⟩
  have hrepr := congrArg (kudoArakiQuotBasis.coord W₀) hc
  rw [Finsupp.sum, map_sum, map_sum] at hrepr
  have hlhs : (∑ x ∈ c.support, kudoArakiQuotBasis.coord W₀ (c x • kudoArakiQuotBasis x.1)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by
          intro h; have hv : I₀.1 = x.1.1 := congrArg Subtype.val h
          exact x.2 (hv ▸ I₀.2.2)), smul_eq_mul, mul_zero]
  have hrhs : (∑ I ∈ s, kudoArakiQuotBasis.coord W₀ (g I • kudoArakiQuotWord I.1)) = g I₀ := by
    rw [Finset.sum_eq_single I₀
      (fun I _ hne ↦ by
        let WI : AllowableWord := ⟨I.1, I.2.1⟩
        rw [map_smul, Module.Basis.coord_apply, ← kudoArakiQuotBasis_apply WI,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (by
            intro h; exact hne (Subtype.ext (congrArg Subtype.val h).symm)),
          smul_eq_mul, mul_zero])
      (fun h ↦ (h hI₀).elim), map_smul, Module.Basis.coord_apply, ← kudoArakiQuotBasis_apply W₀,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact hrhs.symm.trans (hrepr.symm.trans hlhs)

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-basis of May's Dyer–Lashof algebra $\mathcal{R}$ indexed by
`AllowableBasisIndex`. -/
noncomputable def mayAlgebraBasis : Module.Basis AllowableBasisIndex (ZMod 2) DyerLashofAlgebra :=
  Module.Basis.mk linearIndependent_mayWord_allowableBasisIndex
    span_allowableBasisIndex_mayWord_eq_top.ge

/-- Evaluation of `mayAlgebraBasis` on an allowable basis index `I`. -/
@[simp, grind =] theorem mayAlgebraBasis_apply (I : AllowableBasisIndex) :
    mayAlgebraBasis I = mayWord I.1 :=
  Module.Basis.mk_apply linearIndependent_mayWord_allowableBasisIndex
    span_allowableBasisIndex_mayWord_eq_top.ge I

/-- Coordinate representation of `mayWord I.1` in `mayAlgebraBasis`. -/
@[simp, grind =] theorem mayAlgebraBasis_repr_mayWord (I : AllowableBasisIndex) :
    mayAlgebraBasis.repr (mayWord I.1) = Finsupp.single I 1 := by
  rw [← mayAlgebraBasis_apply, Module.Basis.repr_self]

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-linear coordinate isomorphism
$\mathcal{R} \simeq_{\mathbb{Z}/2\mathbb{Z}} (\mathcal{B}_{\mathcal{R}} \to_0
\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def mayAlgebraLinearEquivFinsupp :
    DyerLashofAlgebra ≃ₗ[ZMod 2] (AllowableBasisIndex →₀ ZMod 2) := mayAlgebraBasis.repr

/-- Definitional unfolding of `mayAlgebraLinearEquivFinsupp` as `mayAlgebraBasis.repr`. -/
lemma mayAlgebraLinearEquivFinsupp_def :
    mayAlgebraLinearEquivFinsupp = mayAlgebraBasis.repr := rfl

/-- `mayAlgebraLinearEquivFinsupp` sends `mayWord I.1` to `Finsupp.single I 1`. -/
@[simp, grind =] theorem mayAlgebraLinearEquivFinsupp_mayWord (I : AllowableBasisIndex) :
    mayAlgebraLinearEquivFinsupp (mayWord I.1) = Finsupp.single I 1 :=
  mayAlgebraBasis_repr_mayWord I

/-- Inverse evaluation of `mayAlgebraLinearEquivFinsupp` on a single basis vector. -/
@[simp, grind =] theorem mayAlgebraLinearEquivFinsupp_symm_single (I : AllowableBasisIndex)
    (c : ZMod 2) :
    mayAlgebraLinearEquivFinsupp.symm (Finsupp.single I c) = c • mayWord I.1 := by
  rw [mayAlgebraLinearEquivFinsupp_def, Module.Basis.repr_symm_single, mayAlgebraBasis_apply]
end AllowableBasisTheorem
section LengthGradedBialgebra
private lemma freeCounit_word :
    ∀ I : List ℕ,
      FreeAlgebra.lift (ZMod 2) (fun s : ℕ ↦ if s = 0 then (1 : ZMod 2) else 0) (freeDLWord I) =
        if ∀ s ∈ I, s = 0 then 1 else 0
  | [] => by simp
  | r :: I' => by
    rw [freeDLWord_cons, map_mul, freeDLGen_def, FreeAlgebra.lift_ι_apply, freeCounit_word I']
    rcases r with _ | r <;> simp

/-- `FreeAlgebra.lift` of the counit generator assignment $q_0 \mapsto 1$, $q_{s+1} \mapsto 0$
respects `DyerLashofRel`. -/
theorem mayCounit_rel {x y : FreeAlgebra (ZMod 2) ℕ} (hrel : DyerLashofRel x y) :
    FreeAlgebra.lift (ZMod 2) (fun s : ℕ ↦ if s = 0 then (1 : ZMod 2) else 0) x =
      FreeAlgebra.lift (ZMod 2) (fun s : ℕ ↦ if s = 0 then (1 : ZMod 2) else 0) y := by
  cases hrel with
  | @adem r s h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    simp only [freeDLGen_def, map_mul, FreeAlgebra.lift_ι_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, zero_mul, map_sum, map_smul]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : kudoArakiCoeff (k + 1) s j = 0
    · simp [hj0]
    · obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le'
        (by have := succ_le_of_kudoArakiCoeff_ne_zero hj0; omega : 1 ≤ j)
      simp
  | @negExcess I h =>
    rw [map_zero, freeCounit_word, ite_eq_right]; intro hall; apply h
    rcases I with _ | ⟨r, I'⟩
    · trivial
    · have hdeg0 : multiIndexDegree I' = 0 := by
        have hI' : ∀ s ∈ I', s = 0 := fun s hs ↦ hall s (List.mem_cons_of_mem r hs)
        clear h hall; induction I' with
        | nil => rfl
        | cons a L ih =>
          rw [multiIndexDegree_cons, hI' a (List.mem_cons_self ..),
            ih (fun s hs ↦ hI' s (List.mem_cons_of_mem a hs))]
      simp [hdeg0]

/-- Counit $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\varepsilon \colon \mathcal{R} \to \mathbb{Z}/2\mathbb{Z}$ sending $Q^0 \mapsto 1$ and
$Q^{s+1} \mapsto 0$. -/
def mayCounitAlgHom : DyerLashofAlgebra →ₐ[ZMod 2] ZMod 2 :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) (fun s : ℕ ↦ if s = 0 then (1 : ZMod 2) else 0),
      fun _ _ h ↦ mayCounit_rel h⟩

/-- Definitional unfolding of `mayCounitAlgHom` via `RingQuot.liftAlgHom`. -/
lemma mayCounitAlgHom_def :
    mayCounitAlgHom = RingQuot.liftAlgHom (ZMod 2)
      ⟨FreeAlgebra.lift (ZMod 2) (fun s : ℕ ↦ if s = 0 then (1 : ZMod 2) else 0),
        fun _ _ h ↦ mayCounit_rel h⟩ := rfl

/-- Evaluation of `mayCounitAlgHom` on a generator `mayQ s`. -/
@[grind =] theorem mayCounitAlgHom_mayQ (s : ℕ) :
    mayCounitAlgHom (mayQ s) = if s = 0 then 1 else 0 := by
  rw [mayCounitAlgHom_def, mayQ_def, mayQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply,
    freeDLGen_def, FreeAlgebra.lift_ι_apply]

/-- `mayCounitAlgHom` sends `mayQ 0` to `1`. -/
@[simp, grind =] theorem mayCounitAlgHom_mayQ_zero : mayCounitAlgHom (mayQ 0) = 1 :=
  mayCounitAlgHom_mayQ 0

/-- `mayCounitAlgHom` vanishes on `mayQ (s + 1)`. -/
@[simp, grind =] theorem mayCounitAlgHom_mayQ_succ (s : ℕ) :
    mayCounitAlgHom (mayQ (s + 1)) = 0 := by simp [mayCounitAlgHom_mayQ]

private noncomputable abbrev freeComul :
    FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] DyerLashofAlgebra ⊗[ZMod 2] DyerLashofAlgebra :=
  FreeAlgebra.lift (ZMod 2) fun s : ℕ ↦
    ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a)

private lemma freeComul_gen (s : ℕ) :
    freeComul (freeDLGen s) = ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a) :=
  FreeAlgebra.lift_ι_apply _ s

private lemma freeComul_word_mem_span :
    ∀ I : List ℕ, freeComul (freeDLWord I) ∈
      Submodule.span (ZMod 2) {z : DyerLashofAlgebra ⊗[ZMod 2] DyerLashofAlgebra |
        ∃ U V : List ℕ, U.length = I.length ∧ V.length = I.length ∧
          multiIndexDegree U + multiIndexDegree V = multiIndexDegree I ∧
          mayWord U ⊗ₜ[ZMod 2] mayWord V = z}
  | [] => by
    rw [freeDLWord_nil, map_one, Algebra.TensorProduct.one_def]
    exact Submodule.subset_span ⟨[], [], rfl, rfl, rfl, by rw [mayWord_nil]⟩
  | r :: I' => by
    rw [freeDLWord_cons, map_mul, freeComul_gen, Finset.sum_mul]
    refine sum_mem fun a ha ↦ ?_; rw [Finset.mem_range] at ha
    refine Submodule.span_induction (p := fun w _ ↦ (mayQ a ⊗ₜ[ZMod 2] mayQ (r - a)) * w ∈ _)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun c _ _ hw ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hw)
      (freeComul_word_mem_span I')
    rintro _ ⟨U, V, hlenU, hlenV, hdeg, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayWord_cons]
    exact Submodule.subset_span ⟨a :: U, (r - a) :: V, by simp [hlenU], by simp [hlenV],
      by simp only [multiIndexDegree_cons]; omega, rfl⟩

private lemma freeComul_negExcess {I : List ℕ} (h : ¬ HasAllowableExcessGe 0 I) :
    freeComul (freeDLWord I) = 0 := by
  rcases I with _ | ⟨r, I'⟩
  · exact (h trivial).elim
  · rw [hasAllowableExcessGe_cons, add_zero, not_le] at h
    rw [freeDLWord_cons, map_mul, freeComul_gen, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha ↦ ?_; rw [Finset.mem_range] at ha
    refine Submodule.span_induction (p := fun w _ ↦ (mayQ a ⊗ₜ[ZMod 2] mayQ (r - a)) * w = 0)
      ?_ (mul_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
      (fun c _ _ hw ↦ by rw [mul_smul_comm, hw, smul_zero]) (freeComul_word_mem_span I')
    rintro _ ⟨U, V, _, _, hdeg, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← mayWord_cons, ← mayWord_cons]
    by_cases haU : a < multiIndexDegree U
    · rw [mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega), TensorProduct.zero_tmul]
    · rw [mayWord_eq_zero_of_not_hasAllowableExcessGe
        (I := (r - a) :: V) (by simp; omega), TensorProduct.tmul_zero]

private abbrev LenTwoBounded (M : ℕ) : Type :=
  {I : AllowableBasisIndex // I.1.length = 2 ∧ multiIndexDegree I.1 < M}

private lemma sumAlgEquiv_inl_mul_inr {σ : Type*} (A B : MvPolynomial σ (ZMod 2)) (μ : σ →₀ ℕ) :
    (MvPolynomial.sumAlgEquiv (ZMod 2) σ σ
      (MvPolynomial.rename Sum.inl A * MvPolynomial.rename Sum.inr B)).coeff μ =
      A.coeff μ • B := by
  have hinl : MvPolynomial.sumAlgEquiv (ZMod 2) σ σ (MvPolynomial.rename Sum.inl A) =
      MvPolynomial.map MvPolynomial.C A :=
    AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inl (R := ZMod 2) (S₁ := σ) (S₂ := σ)) A
  have hinr : MvPolynomial.sumAlgEquiv (ZMod 2) σ σ (MvPolynomial.rename Sum.inr B) =
      MvPolynomial.C B :=
    AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ZMod 2) (S₁ := σ) (S₂ := σ)) B
  rw [map_mul, hinl, hinr, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm,
    MvPolynomial.C_mul']

private noncomputable def dyadicExpFin {M : ℕ} (d : Fin M → ℕ) : Fin M →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ 2 ^ d i

private lemma dyadicExpFin_apply {M : ℕ} (d : Fin M → ℕ) (i : Fin M) : dyadicExpFin d i = 2 ^ d i :=
  rfl

private lemma mvSteenrodSq_dyadicExpFin {M : ℕ} (b : ℕ) (d : Fin M → ℕ) :
    mvSteenrodSq b (MvPolynomial.monomial (dyadicExpFin d) 1) =
      ∑ S : Finset (Fin M), if ∑ i ∈ S, 2 ^ d i = b then
        MvPolynomial.monomial (dyadicExpFin fun i ↦ d i + if i ∈ S then 1 else 0) 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod : ∀ f : Fin M → ℕ,
      (∏ i : Fin M, (MvPolynomial.X i : MvPolynomial (Fin M) (ZMod 2)) ^ f i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := fun f ↦ by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]
  have hfac : ∀ i : Fin M,
      mvTotalSteenrodSq (MvPolynomial.X i ^ (2 ^ d i) : MvPolynomial (Fin M) (ZMod 2)) =
        Polynomial.C (MvPolynomial.X i ^ (2 ^ (d i + 1))) * Polynomial.X ^ (2 ^ d i) +
          Polynomial.C (MvPolynomial.X i ^ (2 ^ d i)) := fun i ↦ by
    rw [map_pow, mvTotalSteenrodSq_X, add_pow_char_pow _ _ 2 (d i), mul_pow,
      ← map_pow Polynomial.C, ← map_pow Polynomial.C, ← pow_mul,
      (by ring : 2 * 2 ^ d i = 2 ^ (d i + 1)), add_comm]
  rw [dyadicExpFin, ← hprod, mvSteenrodSq_apply, map_prod]
  simp_rw [hfac]; rw [Finset.prod_add, Finset.powerset_univ, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum,
    ← map_prod Polynomial.C, mul_right_comm, ← map_mul Polynomial.C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hcomb : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin M) (ZMod 2)) ^ (2 ^ (d i + 1))) *
      (∏ i ∈ Finset.univ \ S, MvPolynomial.X i ^ (2 ^ d i)) =
      MvPolynomial.monomial (dyadicExpFin fun i ↦ d i + if i ∈ S then 1 else 0) 1 := by
    rw [dyadicExpFin, ← hprod, mul_comm, ← Finset.prod_sdiff
      (f := fun i : Fin M ↦ (MvPolynomial.X i : MvPolynomial (Fin M) (ZMod 2)) ^
        (2 ^ (d i + if i ∈ S then 1 else 0))) (Finset.subset_univ S)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi])
    rw [Finset.mem_sdiff] at hi; rw [ite_eq_right hi.2, add_zero]
  rw [hcomb]; by_cases heq : ∑ i ∈ S, 2 ^ d i = b
  · subst heq; simp
  · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, mul_zero]

private lemma mvFundamentalProd_eq_dyadicExpFin (M : ℕ) :
    mvFundamentalProd M = MvPolynomial.monomial (dyadicExpFin (0 : Fin M → ℕ)) 1 := by
  rw [mvFundamentalProd_def, dyadicExpFin, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  symm; refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).trans (by simp)
  rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]

private lemma sum_two_pow_indicator {M : ℕ} {S T : Finset (Fin M)} (hsub : S ⊆ T) :
    (∑ i ∈ T, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = T.card + S.card := by
  rw [← Finset.sum_sdiff hsub]
  have h1 : (∑ i ∈ T \ S, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = (T \ S).card :=
    (Finset.sum_congr rfl (g := fun _ ↦ 1) fun i hi ↦ by
      simp [(Finset.mem_sdiff.mp hi).2]).trans (by simp)
  have h2 : (∑ i ∈ S, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = 2 * S.card :=
    (Finset.sum_congr rfl (g := fun _ ↦ 2) fun i hi ↦ by simp [hi]).trans (by simp [mul_comm])
  have h3 := Finset.card_sdiff_add_card_eq_card hsub; omega

private lemma mvSteenrodSq_uM_eq_zero_of_lt {M b : ℕ} (hb : M < b) :
    mvSteenrodSq b (mvFundamentalProd M) = 0 := by
  rw [mvFundamentalProd_eq_dyadicExpFin, mvSteenrodSq_dyadicExpFin]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun hsum ↦ ?_
  have hle : S.card ≤ M := (Finset.card_le_univ S).trans (by simp)
  simp only [Pi.zero_apply, pow_zero, Finset.sum_const, smul_eq_mul, mul_one] at hsum; omega

private lemma mvSteenrodSq_sq_uM_eq_zero_of_lt {M a b : ℕ} (hab : M + b < a) :
    mvSteenrodSq a (mvSteenrodSq b (mvFundamentalProd M)) = 0 := by
  rw [mvFundamentalProd_eq_dyadicExpFin, mvSteenrodSq_dyadicExpFin, map_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_; split_ifs with hS
  · rw [mvSteenrodSq_dyadicExpFin]; refine Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun hT ↦ ?_
    simp only [Pi.zero_apply, pow_zero, Finset.sum_const, smul_eq_mul, mul_one] at hS
    have hbound := (Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans_eq
      (sum_two_pow_indicator (Finset.subset_univ S))
    rw [Finset.card_univ, Fintype.card_fin] at hbound; omega
  · exact map_zero _

private noncomputable def twoStepTarget (M a b : ℕ) : Fin M →₀ ℕ :=
  dyadicExpFin fun i ↦ if i.1 < b then 2 else if i.1 < a - b then 1 else 0

private lemma coeff_twoStepTarget_self_and_lex {M a b a' b' : ℕ}
    (h2b : 2 * b ≤ a) (hM : a - b ≤ M) :
    ((mvSteenrodSq a (mvSteenrodSq b (mvFundamentalProd M))).coeff (twoStepTarget M a b) = 1) ∧
    ((mvSteenrodSq a' (mvSteenrodSq b' (mvFundamentalProd M))).coeff (twoStepTarget M a b) ≠ 0 →
      b < b' ∨ (b' = b ∧ a' = a)) := by
  let S₀ : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 < b
  let T₀ : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 < a - b
  have hcard_lt : ∀ k ≤ M, (Finset.univ.filter fun i : Fin M ↦ i.1 < k).card = k := fun k hk ↦ by
    conv_rhs => rw [← Finset.card_range k]
    exact Finset.card_bij (fun (i : Fin M) _ ↦ i.1)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  have hS₀_card : S₀.card = b := hcard_lt b (by omega)
  have hT₀_sum : (∑ i ∈ T₀, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S₀ then 1 else 0)) = a := by
    have hsub : S₀ ⊆ T₀ := fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    have hT₀_card : T₀.card = a - b := hcard_lt (a - b) hM
    rw [sum_two_pow_indicator hsub]; omega
  have hexp_imp : ∀ {S T : Finset (Fin M)},
      dyadicExpFin (fun i ↦ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0) +
        if i ∈ T then 1 else 0) = twoStepTarget M a b → S₀ ⊆ S ∧ (S = S₀ → T = T₀) := by
    intro S T heq
    have hpt : ∀ i : Fin M, ((if i ∈ S then 1 else 0) + if i ∈ T then 1 else 0) =
        if i.1 < b then 2 else if i.1 < a - b then 1 else 0 := fun i ↦ by
      have hi := DFunLike.congr_fun heq i
      rw [dyadicExpFin_apply, twoStepTarget, dyadicExpFin_apply] at hi
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hi)
    refine ⟨fun i hi ↦ ?_, fun hSS ↦ ?_⟩
    · rw [Finset.mem_filter] at hi; have := hpt i; rw [ite_eq_left hi.2] at this
      by_contra hni; rw [ite_eq_right hni] at this; split_ifs at this <;> omega
    · subst hSS; ext i; have := hpt i
      simp only [S₀, T₀, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      by_cases hb1 : i.1 < b
      · rw [ite_eq_left hb1, ite_eq_left hb1] at this; have hab1 : i.1 < a - b := by omega
        by_cases hiT : i ∈ T <;>
          [exact ⟨fun _ ↦ hab1, fun _ ↦ hiT⟩; (rw [ite_eq_right hiT] at this; omega)]
      · rw [ite_eq_right hb1, ite_eq_right hb1, zero_add] at this
        by_cases hab1 : i.1 < a - b <;> by_cases hiT : i ∈ T <;> simp_all
  have hexp_self : dyadicExpFin (fun i ↦ ((0 : Fin M → ℕ) i + if i ∈ S₀ then 1 else 0) +
      if i ∈ T₀ then 1 else 0) = twoStepTarget M a b := by
    ext i; rw [dyadicExpFin_apply, twoStepTarget, dyadicExpFin_apply]
    simp only [Pi.zero_apply, zero_add, S₀, T₀, Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1; split_ifs <;> omega
  have hexpand : ∀ x y : ℕ,
      (mvSteenrodSq x (mvSteenrodSq y (mvFundamentalProd M))).coeff (twoStepTarget M a b) =
        ∑ S : Finset (Fin M), if S.card = y then ∑ T : Finset (Fin M),
          if (∑ i ∈ T, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = x then
            if dyadicExpFin (fun i ↦ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0) +
              if i ∈ T then 1 else 0) = twoStepTarget M a b then 1 else 0 else 0 else 0 :=
    fun x y ↦ by
      have h0 : (0 : MvPolynomial (Fin M) (ZMod 2)).coeff (twoStepTarget M a b) = 0 := rfl
      rw [mvFundamentalProd_eq_dyadicExpFin, mvSteenrodSq_dyadicExpFin, map_sum,
        MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcardS : (∑ i ∈ S, 2 ^ (0 : Fin M → ℕ) i) = S.card := by simp
      rw [hcardS]; by_cases hy : S.card = y
      · rw [ite_eq_left hy, ite_eq_left hy, mvSteenrodSq_dyadicExpFin, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hx : (∑ i ∈ T, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = x
        · rw [ite_eq_left hx, ite_eq_left hx, MvPolynomial.coeff_monomial]
        · rw [ite_eq_right hx, ite_eq_right hx, h0]
      · rw [ite_eq_right hy, ite_eq_right hy, map_zero, h0]
  refine ⟨?_, fun hne ↦ ?_⟩
  · rw [hexpand, Finset.sum_eq_single S₀ (fun S _ hneS ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ S₀)).elim), ite_eq_left hS₀_card,
      Finset.sum_eq_single T₀ (fun T _ hneT ↦ ?_) (fun h ↦ (h (Finset.mem_univ T₀)).elim),
      ite_eq_left hT₀_sum, ite_eq_left hexp_self]
    · split_ifs with hsum heq <;> [exact (hneT ((hexp_imp heq).2 rfl)).elim; rfl; rfl]
    · split_ifs with hc; swap; · rfl
      refine Finset.sum_eq_zero fun T _ ↦ ?_; split_ifs with hsum heq <;>
        [exact (hneS (Finset.eq_of_subset_of_card_le (hexp_imp heq).1 (by omega)).symm).elim;
          rfl; rfl]
  · rw [hexpand] at hne
    obtain ⟨S, _, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases hc : S.card = b'; swap; · rw [ite_eq_right hc] at hS_ne; exact (hS_ne rfl).elim
    rw [ite_eq_left hc] at hS_ne
    obtain ⟨T, _, hT_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS_ne
    by_cases hsum : (∑ i ∈ T, 2 ^ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0)) = a'
    swap; · rw [ite_eq_right hsum] at hT_ne; exact (hT_ne rfl).elim
    rw [ite_eq_left hsum] at hT_ne
    by_cases heq : dyadicExpFin (fun i ↦ ((0 : Fin M → ℕ) i + if i ∈ S then 1 else 0) +
        if i ∈ T then 1 else 0) = twoStepTarget M a b
    swap; · rw [ite_eq_right heq] at hT_ne; exact (hT_ne rfl).elim
    obtain ⟨hsubS, himpT⟩ := hexp_imp heq
    have hle : b ≤ b' := by rw [← hS₀_card, ← hc]; exact Finset.card_le_card hsubS
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl hlt
    · have hSS : S = S₀ := (Finset.eq_of_subset_of_card_le hsubS (by omega)).symm
      subst hSS; rw [himpT rfl] at hsum; exact Or.inr ⟨rfl, hsum.symm.trans hT₀_sum⟩

private lemma linearIndependent_shiftTwo_uM (M : ℕ) :
    LinearIndependent (ZMod 2) (fun I : LenTwoBounded M ↦
      mvSteenrodWord (dyadicShiftWord M I.1.1) (mvFundamentalProd M)) := by
  classical
  have hpair : ∀ I : LenTwoBounded M,
      ∃ i j : ℕ, I.1.1 = [i, j] ∧ j ≤ i ∧ i ≤ 2 * j ∧ i + j < M := fun I ↦ by
    rcases hL : I.1.1 with _ | ⟨i, _ | ⟨j, _ | _⟩⟩
    · exfalso; have := I.2.1; simp [hL] at this
    · exfalso; have := I.2.1; simp [hL] at this
    · have hall := I.1.2.1; have hex := I.1.2.2; have hdeg := I.2.2
      rw [hL, isAllowableMultiIndex_cons_cons_iff, isAllowableStep_iff] at hall
      rw [hL, hasAllowableExcessGe_cons] at hex
      rw [hL, multiIndexDegree_cons, multiIndexDegree_cons, multiIndexDegree_nil, add_zero] at hdeg
      exact ⟨i, j, rfl, by simpa using hex, hall.1, hdeg⟩
    · exfalso; have := I.2.1; simp [hL] at this
  rw [linearIndependent_iff']; intro s g hsum I₀ hI₀; by_contra hg₀
  let s' := s.filter fun I ↦ g I ≠ 0
  let key : LenTwoBounded M → ℕ := fun I ↦ M - I.1.1.getD 1 0
  obtain ⟨Iₘ, hIₘ_mem, hIₘ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (s'.image key)
    ⟨key I₀, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI₀, hg₀⟩)⟩)
  obtain ⟨iₘ, jₘ, hIₘ_val, hj_le_i, hi_le_2j, hij_lt⟩ := hpair Iₘ
  have hsum' :
      ∑ I ∈ s', g I • mvSteenrodWord (dyadicShiftWord M I.1.1) (mvFundamentalProd M) = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ s), hsum]
    intro I hI hnot; rw [Finset.mem_filter, not_and, not_not] at hnot; rw [hnot hI, zero_smul]
  have hw_eval : ∀ i j : ℕ, mvSteenrodWord (dyadicShiftWord M [i, j]) (mvFundamentalProd M) =
      mvSteenrodSq (2 * M - i) (mvSteenrodSq (M - j) (mvFundamentalProd M)) := fun i j ↦ by
    rw [dyadicShiftWord_cons, dyadicShiftWord_cons, dyadicShiftWord_nil, List.length_singleton,
      List.length_nil, pow_one, pow_zero, one_mul, mvSteenrodWord_cons_apply,
      mvSteenrodWord_cons_apply, mvSteenrodWord_nil_apply]
  have heval := congrArg (fun Q : MvPolynomial (Fin M) (ZMod 2) ↦
    Q.coeff (twoStepTarget M (2 * M - iₘ) (M - jₘ))) hsum'
  have h0 : (0 : MvPolynomial (Fin M) (ZMod 2)).coeff
      (twoStepTarget M (2 * M - iₘ) (M - jₘ)) = 0 := rfl
  rw [h0, MvPolynomial.coeff_sum, Finset.sum_eq_single Iₘ (fun J hJ_mem hne ↦ ?_)
    (fun h ↦ (h hIₘ_mem).elim)] at heval
  · rw [MvPolynomial.coeff_smul, smul_eq_mul, hIₘ_val, hw_eval,
      (coeff_twoStepTarget_self_and_lex (a' := 0) (b' := 0) (by omega) (by omega)).1,
      mul_one] at heval
    exact (Finset.mem_filter.mp hIₘ_mem).2 heval
  · obtain ⟨i', j', hJ_val, _, _, hij'_lt⟩ := hpair J
    rw [MvPolynomial.coeff_smul, smul_eq_mul, hJ_val, hw_eval]
    by_cases hc : (mvSteenrodSq (2 * M - i') (mvSteenrodSq (M - j') (mvFundamentalProd M))).coeff
        (twoStepTarget M (2 * M - iₘ) (M - jₘ)) = 0
    · rw [hc, mul_zero]
    · have hlex := (coeff_twoStepTarget_self_and_lex (by omega) (by omega)).2 hc
      have hle_max : key J ≤ key Iₘ := hIₘ_eq ▸ Finset.le_max' (s'.image key) _
        (Finset.mem_image_of_mem _ hJ_mem)
      simp only [key, hIₘ_val, hJ_val, List.getD_cons_succ, List.getD_cons_zero] at hle_max
      rcases hlex with hlt | ⟨heq1, heq2⟩
      · omega
      · exfalso; apply hne; apply Subtype.ext; apply Subtype.ext
        rw [hJ_val, hIₘ_val]; congr 1 <;> [omega; (congr 1; omega)]

private noncomputable def shiftTwoEval (M : ℕ) :
    DyerLashofAlgebra →ₗ[ZMod 2] MvPolynomial (Fin M) (ZMod 2) :=
  mayAlgebraBasis.constr (ZMod 2) fun I ↦ if I.1.length = 2 ∧ multiIndexDegree I.1 < M then
    mvSteenrodWord (dyadicShiftWord M I.1) (mvFundamentalProd M) else 0

private lemma shiftTwoEval_mayQ_mul_mayQ {M a c : ℕ} (hac : a + c < M) :
    shiftTwoEval M (mayQ a * mayQ c) =
      mvSteenrodSq (2 * M - a) (mvSteenrodSq (M - c) (mvFundamentalProd M)) := by
  have hw : mayQ a * mayQ c = mayWord [a, c] := by simp
  by_cases hca : c ≤ a
  · by_cases ha2c : a ≤ 2 * c
    · let I₀ : AllowableBasisIndex := ⟨[a, c],
        (isAllowableMultiIndex_cons_cons_iff 2 a c []).mpr
          ⟨by rw [isAllowableStep_iff]; exact ha2c, isAllowableMultiIndex_singleton 2 c⟩,
        by simp [hca]⟩
      rw [hw, ← mayAlgebraBasis_apply I₀, shiftTwoEval, Module.Basis.constr_basis,
        ite_eq_left ⟨rfl, by dsimp [I₀]; simp; omega⟩]; simp [I₀]
    · rw [mayQ_mul_mayQ_of_lt (by omega : 2 * c < a), map_sum,
        mvSteenrodSq_sub_eq_sum_kudoArakiCoeff (by omega) hac]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff a c j = 0
      · simp [hj0]
      · rw [map_smul]; congr 1
        have hall_step := isAllowableStep_of_kudoArakiCoeff_ne_zero hj0
        have hj_sum := add_sub_add_of_kudoArakiCoeff_ne_zero hj0
        by_cases hex : j ≤ a + c - j
        · let Ij : AllowableBasisIndex := ⟨[a + c - j, j],
            (isAllowableMultiIndex_cons_cons_iff 2 _ j []).mpr
              ⟨hall_step, isAllowableMultiIndex_singleton 2 j⟩, by simp [hex]⟩
          have hbIj : mayQ (a + c - j) * mayQ j = mayAlgebraBasis Ij := by
            rw [mayAlgebraBasis_apply]; simp [Ij]
          rw [hbIj, shiftTwoEval, Module.Basis.constr_basis,
            ite_eq_left ⟨rfl, by dsimp [Ij]; simp; omega⟩]; simp [Ij]
        · have hw0 : mayQ (a + c - j) * mayQ j = 0 := by
            rw [← mayWord_singleton j, ← mayWord_cons]
            exact mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega)
          rw [hw0, map_zero, mvSteenrodSq_sq_uM_eq_zero_of_lt (by omega)]
  · rw [hw, mayWord_eq_zero_of_not_hasAllowableExcessGe (by simp; omega), map_zero,
      mvSteenrodSq_sq_uM_eq_zero_of_lt (by omega)]

private noncomputable def pairShiftTwoEval (M : ℕ) :
    DyerLashofAlgebra ⊗[ZMod 2] DyerLashofAlgebra →ₗ[ZMod 2]
      MvPolynomial (Fin M ⊕ Fin M) (ZMod 2) :=
  TensorProduct.lift <| (LinearMap.mul (ZMod 2) (MvPolynomial (Fin M ⊕ Fin M) (ZMod 2))).compl₁₂
    ((MvPolynomial.rename Sum.inl).toLinearMap.comp (shiftTwoEval M))
    ((MvPolynomial.rename Sum.inr).toLinearMap.comp (shiftTwoEval M))

private lemma pairShiftTwoEval_basis (M : ℕ) (p : LenTwoBounded M × LenTwoBounded M) :
    pairShiftTwoEval M (mayAlgebraBasis p.1.1 ⊗ₜ[ZMod 2] mayAlgebraBasis p.2.1) =
      MvPolynomial.rename Sum.inl
          (mvSteenrodWord (dyadicShiftWord M p.1.1.1) (mvFundamentalProd M)) *
        MvPolynomial.rename Sum.inr
          (mvSteenrodWord (dyadicShiftWord M p.2.1.1) (mvFundamentalProd M)) := by
  rw [pairShiftTwoEval, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [shiftTwoEval, Module.Basis.constr_basis, ite_eq_left p.1.2,
    Module.Basis.constr_basis, ite_eq_left p.2.2]

private lemma sum_filter_eq_of_zero {α M : Type*} [AddCommMonoid M] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → M) (hz : ∀ x ∈ s, ¬ p x → f x = 0) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter p, f x :=
  (Finset.sum_subset (Finset.filter_subset p s) fun x hx hnot ↦
    hz x hx fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hx, hp⟩)).symm

private lemma pairShiftTwoEval_freeComul_mul {M α β : ℕ} (hαβ : α + β < M) :
    pairShiftTwoEval M (freeComul (freeDLGen α * freeDLGen β)) =
      mvSteenrodSq (4 * M - α) (mvSteenrodSq (2 * M - β)
        (MvPolynomial.rename Sum.inl (mvFundamentalProd M) *
          MvPolynomial.rename Sum.inr (mvFundamentalProd M))) := by
  rw [map_mul, freeComul_gen, freeComul_gen, Finset.sum_mul, map_sum]
  simp_rw [Finset.mul_sum, map_sum]; rw [mvSteenrodSq_mul, map_sum]
  simp_rw [mvSteenrodSq_mul]; rw [Finset.sum_comm]
  rw [sum_filter_eq_of_zero (Finset.range (2 * M - β + 1)) (fun B₁ ↦ M - β ≤ B₁ ∧ B₁ ≤ M)]
  swap
  · intro B₁ hB₁ hnot; rw [Finset.mem_range] at hB₁; refine Finset.sum_eq_zero fun A₁ _ ↦ ?_
    by_cases hgt : M < B₁
    · rw [mvSteenrodSq_rename, mvSteenrodSq_uM_eq_zero_of_lt hgt, map_zero, map_zero, zero_mul]
    · rw [mvSteenrodSq_rename Sum.inr,
        mvSteenrodSq_uM_eq_zero_of_lt (by omega : M < 2 * M - β - B₁), map_zero, map_zero, mul_zero]
  refine Finset.sum_bij' (fun b _ ↦ M - b) (fun B₁ _ ↦ M - B₁)
    (fun b hb ↦ by rw [Finset.mem_range] at hb; rw [Finset.mem_filter, Finset.mem_range]; omega)
    (fun B₁ hB₁ ↦ by rw [Finset.mem_filter] at hB₁; rw [Finset.mem_range]; omega)
    (fun b hb ↦ by rw [Finset.mem_range] at hb; omega)
    (fun B₁ hB₁ ↦ by rw [Finset.mem_filter] at hB₁; omega) fun b hb ↦ ?_
  rw [Finset.mem_range] at hb; rw [(by omega : 2 * M - β - (M - b) = M - (β - b))]
  rw [sum_filter_eq_of_zero (Finset.range (4 * M - α + 1)) (fun A₁ ↦ 2 * M - α ≤ A₁ ∧ A₁ ≤ 2 * M)]
  swap
  · intro A₁ hA₁ hnot; rw [Finset.mem_range] at hA₁
    by_cases hgt : 2 * M < A₁
    · rw [mvSteenrodSq_rename, mvSteenrodSq_rename,
        mvSteenrodSq_sq_uM_eq_zero_of_lt (by omega), map_zero, zero_mul]
    · rw [mvSteenrodSq_rename Sum.inr, mvSteenrodSq_rename Sum.inr,
        mvSteenrodSq_sq_uM_eq_zero_of_lt (by omega : M + (M - (β - b)) < 4 * M - α - A₁),
        map_zero, mul_zero]
  refine Finset.sum_bij' (fun a _ ↦ 2 * M - a) (fun A₁ _ ↦ 2 * M - A₁)
    (fun a ha ↦ by rw [Finset.mem_range] at ha; rw [Finset.mem_filter, Finset.mem_range]; omega)
    (fun A₁ hA₁ ↦ by rw [Finset.mem_filter] at hA₁; rw [Finset.mem_range]; omega)
    (fun a ha ↦ by rw [Finset.mem_range] at ha; omega)
    (fun A₁ hA₁ ↦ by rw [Finset.mem_filter] at hA₁; omega) fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  rw [(by omega : 4 * M - α - (2 * M - a) = 2 * M - (α - a)),
    Algebra.TensorProduct.tmul_mul_tmul, pairShiftTwoEval, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [shiftTwoEval_mayQ_mul_mayQ (by omega), shiftTwoEval_mayQ_mul_mayQ (by omega),
    mvSteenrodSq_rename, mvSteenrodSq_rename, mvSteenrodSq_rename, mvSteenrodSq_rename]

private lemma freeComul_mul_mem_span_lenTwoBounded {M α β : ℕ} (hαβ : α + β < M) :
    freeComul (freeDLGen α * freeDLGen β) ∈
      Submodule.span (ZMod 2) (Set.range fun p : LenTwoBounded M × LenTwoBounded M ↦
        mayAlgebraBasis p.1.1 ⊗ₜ[ZMod 2] mayAlgebraBasis p.2.1) := by
  have hfac : ∀ a c : ℕ, a + c < M → mayQ a * mayQ c ∈
      Submodule.span (ZMod 2) (Set.range fun I : LenTwoBounded M ↦ mayAlgebraBasis I.1) :=
    fun a c hac ↦ by
      have hw : mayQ a * mayQ c = mayWord [a, c] := by simp
      rw [hw, mayWord_eq_sum_filter_rewriteAllowableFinsupp]; refine sum_mem fun W hW ↦ ?_
      obtain ⟨hW_supp, hex⟩ := Finset.mem_filter.mp hW
      obtain ⟨hall, hlen, hdeg, _⟩ := mem_support_rewriteAllowableFinsupp_invariants hW_supp
      let IW : LenTwoBounded M := ⟨⟨W, hall, hex⟩, hlen, by simpa [hdeg] using hac⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨IW, mayAlgebraBasis_apply IW.1⟩)
  rw [map_mul, freeComul_gen, freeComul_gen, Finset.sum_mul]
  refine sum_mem fun a ha ↦ ?_; rw [Finset.mem_range] at ha; rw [Finset.mul_sum]
  refine sum_mem fun b hb ↦ ?_; rw [Finset.mem_range] at hb
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  refine Submodule.span_induction (p := fun u _ ↦ u ⊗ₜ[ZMod 2] (mayQ (α - a) * mayQ (β - b)) ∈ _)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact add_mem h₁ h₂)
    (fun c _ _ hu ↦ by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]; exact
      Submodule.smul_mem _ c hu)
    (hfac a b (by omega))
  rintro _ ⟨I₁, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ mayAlgebraBasis I₁.1 ⊗ₜ[ZMod 2] v ∈ _)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂)
    (fun c _ _ hv ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c hv)
    (hfac (α - a) (β - b) (by omega))
  rintro _ ⟨I₂, rfl⟩; exact Submodule.subset_span ⟨(I₁, I₂), rfl⟩

private lemma linearIndependent_rename_inl_mul_inr {α : Type*} {n : ℕ}
    {f : α → MvPolynomial (Fin n) (ZMod 2)} (hf : LinearIndependent (ZMod 2) f) :
    LinearIndependent (ZMod 2) (fun p : α × α ↦
      MvPolynomial.rename Sum.inl (f p.1) * MvPolynomial.rename Sum.inr (f p.2)) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum p₀ hp₀
  let s₁ := s.image Prod.fst; let s₂ := s.image Prod.snd
  let g' : α × α → ZMod 2 := fun p ↦ if p ∈ s then g p else 0
  have hprod : ∑ a ∈ s₁, ∑ b ∈ s₂,
      g' (a, b) • (MvPolynomial.rename Sum.inl (f a) * MvPolynomial.rename Sum.inr (f b)) = 0 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_subset (fun p hp ↦ Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩) fun p _ hnp ↦ ?_).symm.trans
      ((Finset.sum_congr rfl fun p hp ↦ by simp [g', hp]).trans hsum)
    simp [g', hnp]
  have hμ : ∀ μ : Fin n →₀ ℕ,
      ∑ b ∈ s₂, (∑ a ∈ s₁, g' (a, b) * (f a).coeff μ) • f b = 0 := fun μ ↦ by
    have hc := congrArg (fun Z ↦
      ((MvPolynomial.sumAlgEquiv (ZMod 2) (Fin n) (Fin n)).toLinearMap Z).coeff μ) hprod
    have h0 : (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod 2))).coeff μ = 0 := rfl
    simp only [map_zero, h0, map_sum, MvPolynomial.coeff_sum] at hc; rw [Finset.sum_comm] at hc
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans hc
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, AlgEquiv.toLinearMap_apply, MvPolynomial.coeff_smul, sumAlgEquiv_inl_mul_inr,
      smul_smul]
  have hb : ∀ b ∈ s₂, ∑ a ∈ s₁, g' (a, b) • f a = 0 := fun b _ ↦ by
    ext μ; have h0 : (0 : MvPolynomial (Fin n) (ZMod 2)).coeff μ = 0 := rfl
    rw [h0, MvPolynomial.coeff_sum]
    simpa [MvPolynomial.coeff_smul, smul_eq_mul] using
      linearIndependent_iff'.mp hf s₂ (fun b' ↦ ∑ a ∈ s₁, g' (a, b') * (f a).coeff μ) (hμ μ) b ‹_›
  have h00 := linearIndependent_iff'.mp hf s₁ (fun a ↦ g' (a, p₀.2))
    (hb p₀.2 (Finset.mem_image_of_mem _ hp₀)) p₀.1 (Finset.mem_image_of_mem _ hp₀)
  simpa [g', hp₀] using h00

private lemma eq_of_mem_span_of_linearIndependent {V W ι : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (φ : V →ₗ[ZMod 2] W) (v : ι → V) (hli : LinearIndependent (ZMod 2) (fun i ↦ φ (v i)))
    {x y : V} (hx : x ∈ Submodule.span (ZMod 2) (Set.range v))
    (hy : y ∈ Submodule.span (ZMod 2) (Set.range v)) (heq : φ x = φ y) : x = y := by
  classical
  have hsub : x - y ∈ Submodule.span (ZMod 2) (Set.range v) := sub_mem hx hy
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsub; obtain ⟨c, hc⟩ := hsub
  have hφ0 : c.sum (fun i a ↦ a • φ (v i)) = 0 := by
    have h1 := congrArg φ hc; rw [Finsupp.sum, map_sum, map_sub, heq, sub_self] at h1
    simpa [Finsupp.sum, map_smul] using h1
  have hc0 : c = 0 := Finsupp.ext fun i ↦
    if hi : i ∈ c.support then linearIndependent_iff'.mp hli c.support c hφ0 i hi
    else Finsupp.notMem_support_iff.mp hi
  rw [hc0, Finsupp.sum_zero_index] at hc; exact sub_eq_zero.mp hc.symm

private lemma pairShiftTwoEval_linearIndependent (M : ℕ) :
    LinearIndependent (ZMod 2)
      (fun p : LenTwoBounded M × LenTwoBounded M ↦
        pairShiftTwoEval M (mayAlgebraBasis p.1.1 ⊗ₜ[ZMod 2] mayAlgebraBasis p.2.1)) := by
  classical
  rw [linearIndependent_iff']; intro s g hsum p₀ hp₀
  have hsum' : ∑ p ∈ s, g p • (MvPolynomial.rename Sum.inl
      (mvSteenrodWord (dyadicShiftWord M p.1.1.1) (mvFundamentalProd M)) *
    MvPolynomial.rename Sum.inr
      (mvSteenrodWord (dyadicShiftWord M p.2.1.1) (mvFundamentalProd M))) = 0 :=
    (Finset.sum_congr rfl fun p _ ↦ congrArg (g p • ·) (pairShiftTwoEval_basis M p).symm).trans hsum
  exact linearIndependent_iff'.mp
    (linearIndependent_rename_inl_mul_inr (linearIndependent_shiftTwo_uM M)) s g hsum' p₀ hp₀

private lemma mayComul_rel {x y : FreeAlgebra (ZMod 2) ℕ} (hrel : DyerLashofRel x y) :
    freeComul x = freeComul y := by
  cases hrel with
  | @negExcess I h => rw [map_zero, freeComul_negExcess h]
  | @adem r s hrs =>
    let M : ℕ := r + s + 1
    have hM : r + s < M := Nat.lt_succ_self _
    have hrhs_mem : freeComul (∑ j ∈ Finset.range (r + s + 1),
        kudoArakiCoeff r s j • (freeDLGen (r + s - j) * freeDLGen j)) ∈
        Submodule.span (ZMod 2) (Set.range fun p : LenTwoBounded M × LenTwoBounded M ↦
          mayAlgebraBasis p.1.1 ⊗ₜ[ZMod 2] mayAlgebraBasis p.2.1) := by
      rw [map_sum]; refine sum_mem fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r s j = 0
      · simp [hj0]
      · rw [map_smul]; exact Submodule.smul_mem _ _ (freeComul_mul_mem_span_lenTwoBounded
          (by have := add_sub_add_of_kudoArakiCoeff_ne_zero hj0; omega))
    have heq : pairShiftTwoEval M (freeComul (freeDLGen r * freeDLGen s)) =
        pairShiftTwoEval M (freeComul (∑ j ∈ Finset.range (r + s + 1),
          kudoArakiCoeff r s j • (freeDLGen (r + s - j) * freeDLGen j))) := by
      rw [pairShiftTwoEval_freeComul_mul hM, (by omega : 4 * M = 2 * (2 * M)),
        mvSteenrodSq_sub_eq_sum_kudoArakiCoeff hrs (by omega : r + s < 2 * M), map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : kudoArakiCoeff r s j = 0
      · simp [hj0]
      · rw [map_smul, map_smul, pairShiftTwoEval_freeComul_mul
          (by have := add_sub_add_of_kudoArakiCoeff_ne_zero hj0; omega),
          (by omega : 2 * (2 * M) = 4 * M)]
    exact eq_of_mem_span_of_linearIndependent (pairShiftTwoEval M) _
      (pairShiftTwoEval_linearIndependent M)
      (freeComul_mul_mem_span_lenTwoBounded hM) hrhs_mem heq

/-- Cartan comultiplication $\mathbb{Z}/2\mathbb{Z}$-algebra homomorphism
$\Delta \colon \mathcal{R} \to \mathcal{R} \otimes_{\mathbb{Z}/2\mathbb{Z}} \mathcal{R}$ sending
$Q^s \mapsto \sum_{a=0}^s Q^a \otimes Q^{s-a}$. -/
noncomputable def mayComulAlgHom :
    DyerLashofAlgebra →ₐ[ZMod 2] DyerLashofAlgebra ⊗[ZMod 2] DyerLashofAlgebra :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2)
      (fun s : ℕ ↦ ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a)),
      fun _ _ h ↦ by exact mayComul_rel h⟩

/-- Definitional unfolding of `mayComulAlgHom` via `RingQuot.liftAlgHom`. -/
lemma mayComulAlgHom_def :
    mayComulAlgHom = RingQuot.liftAlgHom (ZMod 2)
      ⟨FreeAlgebra.lift (ZMod 2)
        (fun s : ℕ ↦ ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a)),
        fun _ _ h ↦ by exact mayComul_rel h⟩ := rfl

/-- Cartan coproduct formula for `mayComulAlgHom` on a generator `mayQ s`. -/
@[simp, grind =] theorem mayComulAlgHom_mayQ (s : ℕ) :
    mayComulAlgHom (mayQ s) = ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a) := by
  rw [mayComulAlgHom_def, mayQ_def, mayQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply,
    freeDLGen_def, FreeAlgebra.lift_ι_apply]

private lemma mayComul_coassoc :
    (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
        DyerLashofAlgebra DyerLashofAlgebra DyerLashofAlgebra).toAlgHom.comp
      ((Algebra.TensorProduct.map mayComulAlgHom (.id (ZMod 2) DyerLashofAlgebra)).comp
        mayComulAlgHom) =
      (Algebra.TensorProduct.map (.id (ZMod 2) DyerLashofAlgebra) mayComulAlgHom).comp
        mayComulAlgHom := by
  refine RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ ?_
  change (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
      DyerLashofAlgebra DyerLashofAlgebra DyerLashofAlgebra)
      (Algebra.TensorProduct.map mayComulAlgHom (.id (ZMod 2) DyerLashofAlgebra)
        (mayComulAlgHom (mayQuotHom (freeDLGen s)))) =
    Algebra.TensorProduct.map (.id (ZMod 2) DyerLashofAlgebra) mayComulAlgHom
      (mayComulAlgHom (mayQuotHom (freeDLGen s)))
  rw [mayQuotHom_freeDLGen, mayComulAlgHom_mayQ, map_sum, map_sum, map_sum]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mayComulAlgHom_mayQ,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.assoc_tmul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) (fun y _ ↦ ⟨y.1 + y.2, y.1⟩)
    (fun ⟨u, a⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨a, b⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨u, a⟩ h ↦ Sigma.ext (by simp only [Finset.mem_sigma, Finset.mem_range] at h; dsimp; omega)
      (heq_of_eq rfl))
    (fun ⟨a, b⟩ h ↦ Sigma.ext rfl (heq_of_eq
      (by simp only [Finset.mem_sigma, Finset.mem_range] at h; dsimp; omega)))
    fun ⟨u, a⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      dsimp; rw [(by omega : s - a - (u - a) = s - u)]

private lemma mayComul_rTensor_counit :
    (Algebra.TensorProduct.map mayCounitAlgHom (.id (ZMod 2) DyerLashofAlgebra)).comp
      mayComulAlgHom = (Algebra.TensorProduct.lid (ZMod 2) DyerLashofAlgebra).symm.toAlgHom := by
  refine RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ ?_
  change Algebra.TensorProduct.map mayCounitAlgHom (.id (ZMod 2) DyerLashofAlgebra)
      (mayComulAlgHom (mayQuotHom (freeDLGen s))) =
    (Algebra.TensorProduct.lid (ZMod 2) DyerLashofAlgebra).symm (mayQuotHom (freeDLGen s))
  rw [mayQuotHom_freeDLGen, mayComulAlgHom_mayQ, map_sum, Finset.sum_eq_single 0
    (fun a _ hne ↦ by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hne); simp)
    (fun h ↦ (h (Finset.mem_range.mpr (Nat.zero_lt_succ s))).elim)]
  simp

private lemma mayComul_lTensor_counit :
    (Algebra.TensorProduct.map (.id (ZMod 2) DyerLashofAlgebra) mayCounitAlgHom).comp
      mayComulAlgHom =
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DyerLashofAlgebra).symm.toAlgHom := by
  refine RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ ?_
  change Algebra.TensorProduct.map (.id (ZMod 2) DyerLashofAlgebra) mayCounitAlgHom
      (mayComulAlgHom (mayQuotHom (freeDLGen s))) =
    (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DyerLashofAlgebra).symm (mayQuotHom (freeDLGen s))
  rw [mayQuotHom_freeDLGen, mayComulAlgHom_mayQ, map_sum, Finset.sum_eq_single s
    (fun a ha hne ↦ by
      rw [Finset.mem_range] at ha
      obtain ⟨_, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s - a); simp [hk])
    (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self s))).elim)]
  simp

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-bialgebra structure on May's Dyer–Lashof algebra
$\mathcal{R}$ with Cartan coproduct `mayComulAlgHom` and counit `mayCounitAlgHom`. -/
noncomputable instance instBialgebraDyerLashofAlgebra : Bialgebra (ZMod 2) DyerLashofAlgebra :=
  Bialgebra.ofAlgHom mayComulAlgHom mayCounitAlgHom
    (by exact mayComul_coassoc) (by exact mayComul_rTensor_counit)
    (by exact mayComul_lTensor_counit)

/-- Coalgebra coproduct formula $\Delta(Q^s) = \sum_{a=0}^s Q^a \otimes Q^{s-a}$ in
`DyerLashofAlgebra`. -/
@[simp, grind =] theorem comul_mayQ (s : ℕ) :
    Coalgebra.comul (mayQ s) = ∑ a ∈ Finset.range (s + 1), mayQ a ⊗ₜ[ZMod 2] mayQ (s - a) :=
  mayComulAlgHom_mayQ s

/-- Coalgebra counit evaluation $\varepsilon(Q^s) = \delta_{s, 0}$ in `DyerLashofAlgebra`. -/
@[grind =] theorem counit_mayQ (s : ℕ) :
    Coalgebra.counit (R := ZMod 2) (mayQ s) = if s = 0 then 1 else 0 :=
  mayCounitAlgHom_mayQ s

/-- Coalgebra counit sends `mayQ 0` to `1`. -/
@[simp, grind =] theorem counit_mayQ_zero : Coalgebra.counit (R := ZMod 2) (mayQ 0) = 1 :=
  mayCounitAlgHom_mayQ_zero

/-- Coalgebra counit vanishes on `mayQ (s + 1)`. -/
@[simp, grind =] theorem counit_mayQ_succ (s : ℕ) :
    Coalgebra.counit (R := ZMod 2) (mayQ (s + 1)) = 0 :=
  mayCounitAlgHom_mayQ_succ s

/-- May's Dyer–Lashof bialgebra $\mathcal{R}$ is cocommutative. -/
instance instIsCocommDyerLashofAlgebra : Coalgebra.IsCocomm (ZMod 2) DyerLashofAlgebra where
  comm_comp_comul := by
    let τ := Algebra.TensorProduct.comm (ZMod 2) DyerLashofAlgebra DyerLashofAlgebra
    have hcomm : τ.toAlgHom.comp mayComulAlgHom = mayComulAlgHom := by
      refine RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun s ↦ ?_
      change τ (mayComulAlgHom (mayQuotHom (freeDLGen s))) =
        mayComulAlgHom (mayQuotHom (freeDLGen s))
      rw [mayQuotHom_freeDLGen, mayComulAlgHom_mayQ, map_sum]
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      simp only [τ, Algebra.TensorProduct.comm_tmul, Nat.add_sub_cancel]
      rw [(by omega : s - (s - a) = a)]
    exact congr(($hcomm).toLinearMap)

/-- The length-$k$ homogeneous $\mathbb{Z}/2\mathbb{Z}$-submodule $\mathcal{R}[k] \le \mathcal{R}$
spanned by allowable basis words of length $k$. -/
def mayLengthSubmodule (k : ℕ) : Submodule (ZMod 2) DyerLashofAlgebra :=
  Submodule.span (ZMod 2)
    {x : DyerLashofAlgebra | ∃ I : AllowableBasisIndex, I.1.length = k ∧ mayWord I.1 = x}

/-- Definitional unfolding of `mayLengthSubmodule k` as the span of length-$k$ basis words. -/
lemma mayLengthSubmodule_def (k : ℕ) :
    mayLengthSubmodule k = Submodule.span (ZMod 2)
      {x : DyerLashofAlgebra | ∃ I : AllowableBasisIndex, I.1.length = k ∧ mayWord I.1 = x} := rfl

/-- Every word `mayWord I` (whether allowable or not) belongs to `mayLengthSubmodule I.length`. -/
theorem mayWord_mem_mayLengthSubmodule (I : List ℕ) :
    mayWord I ∈ mayLengthSubmodule I.length := by
  rw [mayWord_eq_sum_filter_rewriteAllowableFinsupp]; refine sum_mem fun W hW ↦ ?_
  obtain ⟨hW_supp, hex⟩ := Finset.mem_filter.mp hW
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨W, isAllowableMultiIndex_of_mem_support_rewriteAllowableFinsupp hW_supp, hex⟩,
      length_of_mem_support_rewriteAllowableFinsupp hW_supp, rfl⟩)

/-- `Coalgebra.comul` maps `mayLengthSubmodule k` into its tensor square. -/
theorem comul_mem_mayLengthSubmodule (k : ℕ) :
    ∀ ⦃c : DyerLashofAlgebra⦄, c ∈ mayLengthSubmodule k →
      Coalgebra.comul (R := ZMod 2) c ∈
        LinearMap.range (TensorProduct.map (mayLengthSubmodule k).subtype
          (mayLengthSubmodule k).subtype) := by
  intro c hc
  refine Submodule.span_induction
    (p := fun u _ ↦ Coalgebra.comul (R := ZMod 2) u ∈
      LinearMap.range (TensorProduct.map (mayLengthSubmodule k).subtype
        (mayLengthSubmodule k).subtype))
    ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun r _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hc
  rintro _ ⟨I, rfl, rfl⟩
  have hcomul_word : Coalgebra.comul (R := ZMod 2) (mayWord I.1) = freeComul (freeDLWord I.1) := by
    change mayComulAlgHom (mayQuotHom (freeDLWord I.1)) = freeComul (freeDLWord I.1)
    rw [mayComulAlgHom_def, mayQuotHom_def, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hcomul_word]
  refine Submodule.span_induction
    (p := fun z _ ↦ z ∈ LinearMap.range (TensorProduct.map (mayLengthSubmodule I.1.length).subtype
      (mayLengthSubmodule I.1.length).subtype))
    ?_ (zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun r _ _ hz ↦ Submodule.smul_mem _ r hz) (freeComul_word_mem_span I.1)
  rintro _ ⟨U, V, hlenU, hlenV, _, rfl⟩
  exact ⟨⟨mayWord U, hlenU ▸ mayWord_mem_mayLengthSubmodule U⟩ ⊗ₜ[ZMod 2]
    ⟨mayWord V, hlenV ▸ mayWord_mem_mayLengthSubmodule V⟩, rfl⟩

/-- The length-$k$ homogeneous subcoalgebra $\mathcal{R}[k]$ of May's Dyer–Lashof algebra
$\mathcal{R}$. -/
noncomputable def mayLengthSubcoalgebra (k : ℕ) :
    TauCeti.Subcoalgebra (ZMod 2) DyerLashofAlgebra :=
  TauCeti.Subcoalgebra.ofSubmodule (mayLengthSubmodule k) (comul_mem_mayLengthSubmodule k)

/-- Definitional unfolding of `mayLengthSubcoalgebra k` via `TauCeti.Subcoalgebra.ofSubmodule`. -/
lemma mayLengthSubcoalgebra_def (k : ℕ) :
    mayLengthSubcoalgebra k =
      TauCeti.Subcoalgebra.ofSubmodule (mayLengthSubmodule k) (comul_mem_mayLengthSubmodule k) :=
  rfl

/-- Membership in `mayLengthSubcoalgebra k` coincides with membership in `mayLengthSubmodule k`. -/
@[simp, grind =] theorem mem_mayLengthSubcoalgebra_iff (k : ℕ) (x : DyerLashofAlgebra) :
    x ∈ mayLengthSubcoalgebra k ↔ x ∈ mayLengthSubmodule k := Iff.rfl

/-- May's Dyer–Lashof algebra decomposes internally by word length:
$\mathcal{R} = \bigoplus_{k \ge 0} \mathcal{R}[k]$. -/
theorem isInternal_mayLengthSubmodule : DirectSum.IsInternal mayLengthSubmodule := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro k; rw [disjoint_iff_inf_le]
    intro x hx; obtain ⟨hxk, hx_other⟩ := Submodule.mem_inf.mp hx; rw [Submodule.mem_bot]
    have h1 : ∀ I : AllowableBasisIndex, I.1.length ≠ k → mayAlgebraBasis.repr x I = 0 :=
      fun I hne ↦ Submodule.span_induction (p := fun u _ ↦ mayAlgebraBasis.coord I u = 0)
        (by
          rintro _ ⟨J, rfl, rfl⟩
          rw [Module.Basis.coord_apply, mayAlgebraBasis_repr_mayWord,
            Finsupp.single_eq_of_ne (fun h ↦
              hne (congrArg (fun K : AllowableBasisIndex ↦ K.1.length) h))])
        (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hxk
    have h2 : ∀ I : AllowableBasisIndex, I.1.length = k → mayAlgebraBasis.repr x I = 0 := by
      intro I heq
      have hker : ⨆ (j : ℕ) (_ : j ≠ k), mayLengthSubmodule j ≤
          LinearMap.ker (mayAlgebraBasis.coord I) :=
        iSup₂_le fun j hj ↦ Submodule.span_le.mpr <| by
          rintro _ ⟨J, rfl, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply,
            mayAlgebraBasis_repr_mayWord, Finsupp.single_eq_of_ne (fun h ↦
              hj (heq ▸ congrArg (fun K : AllowableBasisIndex ↦ K.1.length) h.symm))]
      exact LinearMap.mem_ker.mp (hker hx_other)
    exact mayAlgebraBasis.repr.injective <| Finsupp.ext fun I ↦ by
      rw [map_zero, Finsupp.zero_apply]
      by_cases h : I.1.length = k <;> [exact h2 I h; exact h1 I h]
  · rw [eq_top_iff, ← span_allowableBasisIndex_mayWord_eq_top, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    exact Submodule.mem_iSup_of_mem I.1.length (Submodule.subset_span ⟨I, rfl, rfl⟩)
end LengthGradedBialgebra
end AlgebraicTopology
