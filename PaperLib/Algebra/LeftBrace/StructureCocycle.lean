module

public import PaperLib.Algebra.Divisibility.Garside
public import PaperLib.Algebra.LeftBrace.StructureGroup
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel

/-!
# Structure Monoid and Structure Group 1-Cocycles, Left Brace Realization, and Garside Structure

This module develops the Etingof--Schedler--Soloviev and Chouraqui--Dehornoy divisibility,
Gaussian, 1-cocycle, left brace, and Garside theory of $M(X, r)$ and $G(X, r)$ for an arbitrary
involutive non-degenerate Yang--Baxter solution $(X, r)$, under standard Lean axioms.

## Main declarations

- `YangBaxter.InvolutiveNondegenerateYBESolution.swapConj`, `structureMonoidOpEquiv`: opposite
  solution $r' = \tau \circ r \circ \tau$ and $M(X, r)^{\mathrm{op}} \simeq^* M(X, r')$.
- `YangBaxter.InvolutiveNondegenerateYBESolution.lambdaMonoidHom`, `lambdaGroupHom`, `piM`,
  `theta`, `piMEquiv`, `piMRight`, `piMRightEquiv`: bijective monoid 1-cocycles
  $M(X, r) \simeq (X \to_0 \mathbb{N})$ characterizing left and right divisibility.
- `YangBaxter.InvolutiveNondegenerateYBESolution.structureMonoid_isGaussianMonoid`,
  `structureGroup_isGroupOfFractions`, `structureGroup_isGaussianGroup`, `piG`, `piGEquiv`:
  Gaussianity, Ore group-of-fractions embedding, and bijective 1-cocycle
  $\pi_G : G(X, r) \simeq \mathbb{Z}^{(X)}$.
- `LeftBrace.StructureBrace`, `solEquivRange`,
  `YangBaxter.CycleSet.isNondegenerate_ret_of_isNondegenerate`: left brace realization and
  non-degeneracy of $\mathrm{Ret}(X)$.
- `YangBaxter.InvolutiveNondegenerateYBESolution.garsideDelta`,
  `structureMonoid_isGarsideMonoid`, `structureGroup_isGarsideGroup`: finite-set Garside
  structure.
-/

public section

namespace YangBaxter

namespace InvolutiveNondegenerateYBESolution

section OppositeSolutions

variable {X : Type*}

private def swap3 (t : X × X × X) : X × X × X := (t.2.2, t.2.1, t.1)

private lemma map12_swapConj (r : X × X → X × X) (t : X × X × X) :
    map12 (Prod.swap ∘ r ∘ Prod.swap) t = swap3 (map23 r (swap3 t)) := rfl

private lemma map23_swapConj (r : X × X → X × X) (t : X × X × X) :
    map23 (Prod.swap ∘ r ∘ Prod.swap) t = swap3 (map12 r (swap3 t)) := rfl

/-- The conjugate opposite solution $r' = \tau \circ r \circ \tau$. -/
noncomputable def swapConj (r : InvolutiveNondegenerateYBESolution X) :
    InvolutiveNondegenerateYBESolution X where
  toFun := Prod.swap ∘ r ∘ Prod.swap
  isYBESolution' := (isYBESolution_iff_forall _).mpr fun x y z ↦ by
    have hs := congr_arg swap3 ((isYBESolution_iff_forall r).mp r.isYBESolution z y x)
    simpa only [map12_swapConj, map23_swapConj, swap3, Prod.fst_swap, Prod.snd_swap] using hs.symm
  involutive' p := by simp only [Function.comp_apply, Prod.swap_swap, apply_apply]
  bijective_left' x := by simpa only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    Prod.swap_prod_mk, ybeLeft_def, ybeRight_def, toFun_eq_coe] using r.bijective_right' x
  bijective_right' y := by simpa only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    Prod.swap_prod_mk, ybeLeft_def, ybeRight_def, toFun_eq_coe] using r.bijective_left' y

theorem swapConj_def (r : InvolutiveNondegenerateYBESolution X) :
    (r.swapConj : X × X → X × X) = Prod.swap ∘ r ∘ Prod.swap := by rfl

@[simp, grind =] theorem swapConj_apply (r : InvolutiveNondegenerateYBESolution X) (x y : X) :
    r.swapConj (x, y) = (r.rightPerm x y, r.leftPerm y x) := by rfl

@[simp, grind =] theorem swapConj_leftPerm (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.swapConj.leftPerm x = r.rightPerm x := Equiv.ext fun _ ↦ by rfl

@[simp, grind =] theorem swapConj_rightPerm (r : InvolutiveNondegenerateYBESolution X) (y : X) :
    r.swapConj.rightPerm y = r.leftPerm y := Equiv.ext fun _ ↦ by rfl

@[simp, grind =] theorem swapConj_swapConj (r : InvolutiveNondegenerateYBESolution X) :
    r.swapConj.swapConj = r := ext fun ⟨_, _⟩ ↦ by rfl

private noncomputable def structureMonoidToSwapOp (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r →* (StructureMonoid r.swapConj)ᵐᵒᵖ :=
  StructureMonoid.lift (fun x ↦ MulOpposite.op (StructureMonoid.of r.swapConj x)) fun x y ↦ by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 1
    simpa only [swapConj_apply, rightPerm_apply, leftPerm_apply] using
      StructureMonoid.of_mul_of_eq r.swapConj y x

private noncomputable def structureMonoidSwapToOp (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r.swapConj →* (StructureMonoid r)ᵐᵒᵖ :=
  StructureMonoid.lift (fun x ↦ MulOpposite.op (StructureMonoid.of r x)) fun x y ↦ by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 1
    simpa only [swapConj_apply, rightPerm_apply, leftPerm_apply] using
      StructureMonoid.of_mul_of_eq r y x

private def doubleUnopHom {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]
    (f : M →* Nᵐᵒᵖ) (g : N →* Pᵐᵒᵖ) : M →* P where
  toFun z := MulOpposite.unop (g (MulOpposite.unop (f z)))
  map_one' := by simp only [map_one, MulOpposite.unop_one]
  map_mul' _ _ := by simp only [map_mul, MulOpposite.unop_mul]

/-- Canonical monoid isomorphism $M(X, r)^{\mathrm{op}} \simeq^* M(X, r')$. -/
noncomputable def structureMonoidOpEquiv (r : InvolutiveNondegenerateYBESolution X) :
    (StructureMonoid r)ᵐᵒᵖ ≃* StructureMonoid r.swapConj where
  toFun m := MulOpposite.unop (structureMonoidToSwapOp r (MulOpposite.unop m))
  invFun m' := structureMonoidSwapToOp r m'
  left_inv m := MulOpposite.rec' (fun a ↦ congr_arg MulOpposite.op <|
    DFunLike.congr_fun (StructureMonoid.ext fun x ↦ by
      simp only [doubleUnopHom, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply,
        structureMonoidToSwapOp, structureMonoidSwapToOp, StructureMonoid.lift_of,
        MulOpposite.unop_op] :
      doubleUnopHom (structureMonoidToSwapOp r) (structureMonoidSwapToOp r) = MonoidHom.id _) a) m
  right_inv m' := DFunLike.congr_fun (StructureMonoid.ext fun x ↦ by
    simp only [doubleUnopHom, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply,
      structureMonoidSwapToOp, structureMonoidToSwapOp, StructureMonoid.lift_of,
      MulOpposite.unop_op] :
    doubleUnopHom (structureMonoidSwapToOp r) (structureMonoidToSwapOp r) = MonoidHom.id _) m'
  map_mul' _ _ := by simp only [MulOpposite.unop_mul, map_mul]

@[simp, grind =] theorem structureMonoidOpEquiv_op_of (r : InvolutiveNondegenerateYBESolution X)
    (x : X) : r.structureMonoidOpEquiv (MulOpposite.op (StructureMonoid.of r x)) =
      StructureMonoid.of r.swapConj x := by
  change MulOpposite.unop (structureMonoidToSwapOp r (StructureMonoid.of r x)) = _
  simp only [structureMonoidToSwapOp, StructureMonoid.lift_of, MulOpposite.unop_op]

@[simp, grind =] theorem structureMonoidOpEquiv_symm_of (r : InvolutiveNondegenerateYBESolution X)
    (x : X) : r.structureMonoidOpEquiv.symm (StructureMonoid.of r.swapConj x) =
      MulOpposite.op (StructureMonoid.of r x) := by
  change structureMonoidSwapToOp r (StructureMonoid.of r.swapConj x) = _
  simp only [structureMonoidSwapToOp, StructureMonoid.lift_of]

end OppositeSolutions

section PermutationActions

variable {X : Type*}

/-- Canonical monoid homomorphism $\lambda : M(X, r) \to^* \mathrm{Sym}(X)$. -/
noncomputable def lambdaMonoidHom (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r →* Equiv.Perm X :=
  StructureMonoid.lift r.leftPerm fun x y ↦ r.leftPerm_mul_leftPerm x y

@[simp, grind =] theorem lambdaMonoidHom_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.lambdaMonoidHom (StructureMonoid.of r x) = r.leftPerm x := StructureMonoid.lift_of _ _ x

/-- Canonical group homomorphism $\lambda : G(X, r) \to^* \mathrm{Sym}(X)$. -/
noncomputable def lambdaGroupHom (r : InvolutiveNondegenerateYBESolution X) :
    StructureGroup r →* Equiv.Perm X :=
  StructureGroup.toGroup r.leftPerm fun x y ↦ r.leftPerm_mul_leftPerm x y

@[simp, grind =] theorem lambdaGroupHom_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.lambdaGroupHom (StructureGroup.of r x) = r.leftPerm x := StructureGroup.toGroup_of _ _ x

@[simp, grind =] theorem lambdaGroupHom_ofMonoidHom (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) :
    r.lambdaGroupHom (StructureGroup.ofMonoidHom r m) = r.lambdaMonoidHom m :=
  DFunLike.congr_fun (StructureMonoid.ext
    (φ := r.lambdaGroupHom.comp (StructureGroup.ofMonoidHom r)) (ψ := r.lambdaMonoidHom)
    fun x ↦ by simp only [MonoidHom.comp_apply, StructureGroup.ofMonoidHom_of,
      lambdaGroupHom_of, lambdaMonoidHom_of]) m

end PermutationActions

section MonoidCocycle

variable {X : Type*}

private structure SemidirectNatPerm (X : Type*) where
  fst : X →₀ ℕ
  snd : Equiv.Perm X

private noncomputable instance instMonoidSemidirectNatPerm : Monoid (SemidirectNatPerm X) where
  one := ⟨0, 1⟩; mul p q := ⟨p.fst + Finsupp.mapDomain p.snd q.fst, p.snd * q.snd⟩
  mul_assoc p q s := by
    have hcomp : (p.snd * q.snd : Equiv.Perm X) = (p.snd : X → X) ∘ (q.snd : X → X) := rfl
    change (⟨p.fst + Finsupp.mapDomain p.snd q.fst + Finsupp.mapDomain (p.snd * q.snd) s.fst,
        (p.snd * q.snd) * s.snd⟩ : SemidirectNatPerm X) =
      ⟨p.fst + Finsupp.mapDomain p.snd (q.fst + Finsupp.mapDomain q.snd s.fst),
        p.snd * (q.snd * s.snd)⟩
    rw [hcomp, Finsupp.mapDomain_comp, Finsupp.mapDomain_add, add_assoc, mul_assoc]
  one_mul p := by
    change (⟨0 + Finsupp.mapDomain (id : X → X) p.fst, 1 * p.snd⟩ : SemidirectNatPerm X) = p
    rw [Finsupp.mapDomain_id, zero_add, one_mul]
  mul_one p := by
    change (⟨p.fst + Finsupp.mapDomain p.snd 0, p.snd * 1⟩ : SemidirectNatPerm X) = p
    rw [Finsupp.mapDomain_zero, add_zero, mul_one]

private noncomputable def piMHom (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r →* SemidirectNatPerm X :=
  StructureMonoid.lift (fun x ↦ ⟨Finsupp.single x 1, r.leftPerm x⟩) fun x y ↦ by
    change (⟨Finsupp.single x 1 + Finsupp.mapDomain (r.leftPerm x) (Finsupp.single y 1),
        r.leftPerm x * r.leftPerm y⟩ : SemidirectNatPerm X) =
      ⟨Finsupp.single (r (x, y)).1 1 +
          Finsupp.mapDomain (r.leftPerm (r (x, y)).1) (Finsupp.single (r (x, y)).2 1),
        r.leftPerm (r (x, y)).1 * r.leftPerm (r (x, y)).2⟩
    have h1 : r.leftPerm (r (x, y)).1 (r (x, y)).2 = x := by
      have h := r.rightPerm_eq_leftPerm_symm_leftPerm x y
      rw [r.rightPerm_apply, r.leftPerm_apply] at h
      simpa only [h] using (r.leftPerm (r (x, y)).1).apply_symm_apply x
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, h1, r.leftPerm_apply x y,
      add_comm (Finsupp.single x 1), r.leftPerm_mul_leftPerm x y]; rfl

private lemma piMHom_snd (r : InvolutiveNondegenerateYBESolution X) (m : StructureMonoid r) :
    (piMHom r m).snd = r.lambdaMonoidHom m := DFunLike.congr_fun
  (StructureMonoid.ext fun x ↦ by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, piMHom, StructureMonoid.lift_of,
      lambdaMonoidHom_of] :
    ({ toFun := fun a ↦ (piMHom r a).snd, map_one' := by rw [map_one]; rfl
       map_mul' := fun _ _ ↦ by rw [map_mul]; rfl } : StructureMonoid r →* Equiv.Perm X) =
      r.lambdaMonoidHom) m

/-- The canonical 1-cocycle $\pi_M : M(X, r) \to (X \to_0 \mathbb{N})$. -/
noncomputable def piM (r : InvolutiveNondegenerateYBESolution X) (m : StructureMonoid r) :
    X →₀ ℕ := (piMHom r m).fst

@[simp, grind =] theorem piM_one (r : InvolutiveNondegenerateYBESolution X) : r.piM 1 = 0 := by
  change (piMHom r 1).fst = 0; rw [map_one]; rfl

@[simp, grind =] theorem piM_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.piM (StructureMonoid.of r x) = Finsupp.single x 1 := by
  change (piMHom r _).fst = _; simp only [piMHom, StructureMonoid.lift_of]

@[simp, grind =] theorem piM_mul (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) :
    r.piM (a * b) = r.piM a + Finsupp.mapDomain (r.lambdaMonoidHom a) (r.piM b) := by
  change (piMHom r (a * b)).fst = _; rw [map_mul]
  change (piMHom r a).fst + Finsupp.mapDomain (piMHom r a).snd (piMHom r b).fst = _
  rw [piMHom_snd]; rfl

private noncomputable def degNat (u : X →₀ ℕ) : ℕ := u.sum fun _ k ↦ k

private lemma degNat_zero : degNat (0 : X →₀ ℕ) = 0 := Finsupp.sum_zero_index

private lemma degNat_single (x : X) (n : ℕ) : degNat (Finsupp.single x n) = n :=
  Finsupp.sum_single_index rfl

private lemma degNat_add (u v : X →₀ ℕ) : degNat (u + v) = degNat u + degNat v :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma degNat_mapDomain (f : X → X) (u : X →₀ ℕ) :
    degNat (Finsupp.mapDomain f u) = degNat u :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma degNat_eq_zero_iff (u : X →₀ ℕ) : degNat u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact degNat_zero⟩
  ext x; by_contra hx
  have hle : u x ≤ degNat u := Finset.single_le_sum (f := fun x ↦ u x)
    (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx)
  rw [h] at hle; exact hx (Nat.le_zero.mp hle)

private lemma degNat_step_lt {f : X → X} {u : X →₀ ℕ} {x : X} (hx : x ∈ u.support) :
    degNat (Finsupp.mapDomain f (u - Finsupp.single x 1)) < degNat u := by
  have hdeg := congr_arg degNat
    (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hx))
  rw [degNat_add, degNat_single] at hdeg; rw [degNat_mapDomain]; omega

theorem piM_sum_eq_length (r : InvolutiveNondegenerateYBESolution X) (m : StructureMonoid r) :
    (r.piM m).sum (fun _ k ↦ k) = StructureMonoid.length m := by
  have hmem : m ∈ Submonoid.closure (Set.range (StructureMonoid.of r)) := by
    rw [StructureMonoid.closure_range_of]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨x, rfl⟩; rw [piM_of, StructureMonoid.length_of]; exact degNat_single x 1
  | one => rw [piM_one, StructureMonoid.length_one]; exact degNat_zero
  | mul a b _ _ iha ihb =>
    change degNat (r.piM (a * b)) = StructureMonoid.length (a * b)
    rw [piM_mul, StructureMonoid.length_mul, degNat_add, degNat_mapDomain]
    exact congrArg₂ (· + ·) iha ihb

@[simp, grind =] theorem piM_eq_zero_iff (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) : r.piM m = 0 ↔ m = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact r.piM_one⟩
  rw [← StructureMonoid.length_eq_zero_iff, ← r.piM_sum_eq_length m, h]; exact degNat_zero

/-- Inverse map $\theta : (X \to_0 \mathbb{N}) \to M(X, r)$ by recursion on $\sum_x u(x)$. -/
noncomputable def theta (r : InvolutiveNondegenerateYBESolution X) (u : X →₀ ℕ) :
    StructureMonoid r :=
  @dite _ (u = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hu ↦
    let x := (Finsupp.support_nonempty_iff.mpr hu).choose
    StructureMonoid.of r x * theta r (Finsupp.mapDomain (r.sigmaPerm x) (u - Finsupp.single x 1))
termination_by degNat u
decreasing_by exact degNat_step_lt (Finsupp.support_nonempty_iff.mpr hu).choose_spec

@[simp, grind =] theorem theta_zero (r : InvolutiveNondegenerateYBESolution X) :
    r.theta 0 = 1 := by rw [theta]; simp only [↓reduceDIte]

private lemma sub_single_pair {u : X →₀ ℕ} {x₀ x : X} (hx₀ : x₀ ∈ u.support) (hx : x ∈ u.support)
    (hne : x ≠ x₀) :
    let w := u - Finsupp.single x₀ 1 - Finsupp.single x 1
    u - Finsupp.single x₀ 1 = Finsupp.single x 1 + w ∧
      u - Finsupp.single x 1 = Finsupp.single x₀ 1 + w := by
  classical
  have hx₀_pos : 1 ≤ u x₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx₀)
  have hx_pos : 1 ≤ u x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
  constructor <;>
  · ext z; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> simp_all

private lemma theta_eq_of_mul_aux (r : InvolutiveNondegenerateYBESolution X) :
    ∀ (n : ℕ) (u : X →₀ ℕ), degNat u = n → ∀ x ∈ u.support,
      r.theta u = StructureMonoid.of r x *
        r.theta (Finsupp.mapDomain (r.sigmaPerm x) (u - Finsupp.single x 1)) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn x hx
    have hu : u ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨x, hx⟩
    let x₀ := (Finsupp.support_nonempty_iff.mpr hu).choose
    have hx₀ : x₀ ∈ u.support := (Finsupp.support_nonempty_iff.mpr hu).choose_spec
    have htheta : r.theta u = StructureMonoid.of r x₀ *
        r.theta (Finsupp.mapDomain (r.sigmaPerm x₀) (u - Finsupp.single x₀ 1)) := by
      conv_lhs => rw [theta]
      simp only [hu, ↓reduceDIte]; rfl
    by_cases hxx₀ : x = x₀
    · subst hxx₀; exact htheta
    obtain ⟨hsub₀, hsub⟩ := sub_single_pair hx₀ hx hxx₀
    let w := u - Finsupp.single x₀ 1 - Finsupp.single x 1
    let y := r.sigmaPerm x₀ x; let y' := r.sigmaPerm x x₀
    let u₀ := Finsupp.mapDomain (r.sigmaPerm x₀) (u - Finsupp.single x₀ 1)
    let u₁ := Finsupp.mapDomain (r.sigmaPerm x) (u - Finsupp.single x 1)
    have hu₀_eq : u₀ = Finsupp.single y 1 + Finsupp.mapDomain (r.sigmaPerm x₀) w := by
      dsimp only [u₀]; rw [hsub₀, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    have hu₁_eq : u₁ = Finsupp.single y' 1 + Finsupp.mapDomain (r.sigmaPerm x) w := by
      dsimp only [u₁]; rw [hsub, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    have ih₀ := ih (degNat u₀) (hn ▸ degNat_step_lt hx₀) u₀ rfl y (by
      rw [hu₀_eq, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    have ih₁ := ih (degNat u₁) (hn ▸ degNat_step_lt hx) u₁ rfl y' (by
      rw [hu₁_eq, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    have hsub_u₀ : u₀ - Finsupp.single y 1 = Finsupp.mapDomain (r.sigmaPerm x₀) w := by
      rw [hu₀_eq, add_comm]; ext z; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hsub_u₁ : u₁ - Finsupp.single y' 1 = Finsupp.mapDomain (r.sigmaPerm x) w := by
      rw [hu₁_eq, add_comm]; ext z; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hr_pair : r (x₀, y) = (x, y') := Prod.ext (r.leftPerm_sigmaPerm x₀ x) (by
      change r.rightPerm y x₀ = r.sigmaPerm x x₀; rw [r.rightPerm_eq_sigmaPerm_leftPerm x₀ y]
      change r.sigmaPerm (r.leftPerm x₀ (r.sigmaPerm x₀ x)) x₀ = r.sigmaPerm x x₀
      rw [r.leftPerm_sigmaPerm x₀ x])
    rw [htheta]; change StructureMonoid.of r x₀ * r.theta u₀ = StructureMonoid.of r x * r.theta u₁
    rw [ih₀, ih₁, ← mul_assoc, ← mul_assoc,
      show StructureMonoid.of r x₀ * StructureMonoid.of r y =
          StructureMonoid.of r x * StructureMonoid.of r y' from by
        simpa only [hr_pair] using StructureMonoid.of_mul_of_eq r x₀ y,
      hsub_u₀, hsub_u₁, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
      show (r.sigmaPerm y : X → X) ∘ r.sigmaPerm x₀ = r.sigmaPerm y' ∘ r.sigmaPerm x from
        funext (r.cycle_eq_sigmaPerm x₀ x)]

theorem theta_eq_of_mul (r : InvolutiveNondegenerateYBESolution X)
    {u : X →₀ ℕ} {x : X} (hx : x ∈ u.support) :
    r.theta u = StructureMonoid.of r x *
      r.theta (Finsupp.mapDomain (r.sigmaPerm x) (u - Finsupp.single x 1)) :=
  r.theta_eq_of_mul_aux (degNat u) u rfl x hx

@[simp, grind =] theorem theta_single (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.theta (Finsupp.single x 1) = StructureMonoid.of r x := by
  have hx : x ∈ (Finsupp.single x (1 : ℕ)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
  rw [r.theta_eq_of_mul hx, tsub_self, Finsupp.mapDomain_zero, theta_zero, mul_one]

theorem theta_add_mapDomain (r : InvolutiveNondegenerateYBESolution X)
    (a : StructureMonoid r) (v : X →₀ ℕ) :
    r.theta (r.piM a + Finsupp.mapDomain (r.lambdaMonoidHom a) v) = a * r.theta v := by
  suffices h : ∀ w : X →₀ ℕ,
      r.theta (r.piM a + Finsupp.mapDomain (r.lambdaMonoidHom a) w) = a * r.theta w from h v
  have hmem : a ∈ Submonoid.closure (Set.range (StructureMonoid.of r)) := by
    rw [StructureMonoid.closure_range_of]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    intro w; rcases hy with ⟨x, rfl⟩
    let u := Finsupp.single x 1 + Finsupp.mapDomain (r.leftPerm x) w
    have hx : x ∈ u.support := by
      rw [Finsupp.mem_support_iff]
      simp only [u, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hsub : u - Finsupp.single x 1 = Finsupp.mapDomain (r.leftPerm x) w := by
      ext z; simp only [u, Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [piM_of, lambdaMonoidHom_of]; change r.theta u = StructureMonoid.of r x * r.theta w
    rw [r.theta_eq_of_mul hx, hsub, ← Finsupp.mapDomain_comp,
      show (r.sigmaPerm x : X → X) ∘ r.leftPerm x = id from funext (r.sigmaPerm_leftPerm x),
      Finsupp.mapDomain_id]
  | one =>
    intro w; rw [piM_one, zero_add, map_one]
    change r.theta (Finsupp.mapDomain id w) = 1 * r.theta w; rw [Finsupp.mapDomain_id, one_mul]
  | mul a₁ a₂ _ _ iha₁ iha₂ =>
    intro w
    have hcomp : (r.lambdaMonoidHom (a₁ * a₂) : X → X) =
        (r.lambdaMonoidHom a₁ : X → X) ∘ (r.lambdaMonoidHom a₂ : X → X) := by rw [map_mul]; rfl
    rw [piM_mul, hcomp, Finsupp.mapDomain_comp, add_assoc, ← Finsupp.mapDomain_add,
      iha₁ (r.piM a₂ + Finsupp.mapDomain (r.lambdaMonoidHom a₂) w), iha₂ w, mul_assoc]

@[simp, grind =] theorem theta_piM (r : InvolutiveNondegenerateYBESolution X)
    (a : StructureMonoid r) : r.theta (r.piM a) = a := by
  have h := r.theta_add_mapDomain a 0
  rwa [Finsupp.mapDomain_zero, add_zero, theta_zero, mul_one] at h

private lemma piM_theta_aux (r : InvolutiveNondegenerateYBESolution X) :
    ∀ (n : ℕ) (u : X →₀ ℕ), degNat u = n → r.piM (r.theta u) = u := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn; by_cases hu : u = 0
    · subst hu; rw [theta_zero, piM_one]
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hu
    let v := Finsupp.mapDomain (r.sigmaPerm x) (u - Finsupp.single x 1)
    rw [r.theta_eq_of_mul hx, piM_mul, piM_of, lambdaMonoidHom_of,
      ih (degNat v) (hn ▸ degNat_step_lt hx) v rfl]
    dsimp only [v]; rw [← Finsupp.mapDomain_comp,
      show (r.leftPerm x : X → X) ∘ r.sigmaPerm x = id from funext (r.leftPerm_sigmaPerm x),
      Finsupp.mapDomain_id, add_comm]
    exact Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hx)

@[simp, grind =] theorem piM_theta (r : InvolutiveNondegenerateYBESolution X) (u : X →₀ ℕ) :
    r.piM (r.theta u) = u := r.piM_theta_aux (degNat u) u rfl

/-- Canonical bijection $\pi_M : M(X, r) \simeq (X \to_0 \mathbb{N})$ with inverse $\theta$. -/
noncomputable def piMEquiv (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r ≃ (X →₀ ℕ) where
  toFun := r.piM; invFun := r.theta; left_inv := r.theta_piM; right_inv := r.piM_theta

@[simp, grind =] theorem piMEquiv_apply (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) : r.piMEquiv m = r.piM m := by rfl

@[simp, grind =] theorem piMEquiv_symm_apply (r : InvolutiveNondegenerateYBESolution X)
    (u : X →₀ ℕ) : r.piMEquiv.symm u = r.theta u := by rfl

@[grind =] theorem piMEquiv_symm_single (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.piMEquiv.symm (Finsupp.single x 1) = StructureMonoid.of r x := r.theta_single x

theorem piMEquiv_symm_apply_add_mapDomain (r : InvolutiveNondegenerateYBESolution X)
    (a : StructureMonoid r) (v : X →₀ ℕ) :
    r.piMEquiv.symm (r.piM a + Finsupp.mapDomain (r.lambdaMonoidHom a) v) =
      a * r.piMEquiv.symm v := r.theta_add_mapDomain a v

theorem structureMonoid_leftDvd_iff_piM_le (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.LeftDvd a b ↔ r.piM a ≤ r.piM b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hle ↦ ?_⟩
  · subst hc; rw [piM_mul]; exact le_self_add
  · refine ⟨r.theta (Finsupp.mapDomain ((r.lambdaMonoidHom a)⁻¹ : Equiv.Perm X)
      (r.piM b - r.piM a)), r.piMEquiv.injective ?_⟩
    simp only [piMEquiv_apply, piM_mul, piM_theta]
    rw [← Finsupp.mapDomain_comp, show ((r.lambdaMonoidHom a : Equiv.Perm X) : X → X) ∘
        ((r.lambdaMonoidHom a)⁻¹ : Equiv.Perm X) = id from
      funext (r.lambdaMonoidHom a).apply_symm_apply, Finsupp.mapDomain_id]
    exact (add_tsub_cancel_of_le hle).symm

/-- The right-hand 1-cocycle $\pi_M^{\mathrm{op}} : M(X, r) \to (X \to_0 \mathbb{N})$. -/
noncomputable def piMRight (r : InvolutiveNondegenerateYBESolution X) (m : StructureMonoid r) :
    X →₀ ℕ := r.swapConj.piM (r.structureMonoidOpEquiv (MulOpposite.op m))

theorem piMRight_def (r : InvolutiveNondegenerateYBESolution X) (m : StructureMonoid r) :
    r.piMRight m = r.swapConj.piM (r.structureMonoidOpEquiv (MulOpposite.op m)) := by rfl

@[simp, grind =] theorem piMRight_one (r : InvolutiveNondegenerateYBESolution X) :
    r.piMRight 1 = 0 := by rw [piMRight_def, MulOpposite.op_one, map_one, piM_one]

@[simp, grind =] theorem piMRight_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.piMRight (StructureMonoid.of r x) = Finsupp.single x 1 := by
  rw [piMRight_def, structureMonoidOpEquiv_op_of, piM_of]

@[simp, grind =] theorem piMRight_mul (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) :
    r.piMRight (a * b) = r.piMRight b + Finsupp.mapDomain
      (r.swapConj.lambdaMonoidHom (r.structureMonoidOpEquiv (MulOpposite.op b)))
      (r.piMRight a) := by
  rw [piMRight_def, MulOpposite.op_mul, map_mul, piM_mul]; rfl

theorem piMRight_sum_eq_length (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) : (r.piMRight m).sum (fun _ k ↦ k) = StructureMonoid.length m := by
  rw [piMRight_def, piM_sum_eq_length]
  have hmem : m ∈ Submonoid.closure (Set.range (StructureMonoid.of r)) := by
    rw [StructureMonoid.closure_range_of]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨x, rfl⟩
    rw [structureMonoidOpEquiv_op_of, StructureMonoid.length_of, StructureMonoid.length_of]
  | one =>
    rw [MulOpposite.op_one, map_one, StructureMonoid.length_one, StructureMonoid.length_one]
  | mul a b _ _ iha ihb =>
    rw [MulOpposite.op_mul, map_mul, StructureMonoid.length_mul, StructureMonoid.length_mul,
      iha, ihb, add_comm]

/-- The canonical bijection $\pi_M^{\mathrm{op}} : M(X, r) \simeq (X \to_0 \mathbb{N})$. -/
noncomputable def piMRightEquiv (r : InvolutiveNondegenerateYBESolution X) :
    StructureMonoid r ≃ (X →₀ ℕ) :=
  MulOpposite.opEquiv.trans (r.structureMonoidOpEquiv.toEquiv.trans r.swapConj.piMEquiv)

@[simp, grind =] theorem piMRightEquiv_apply (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) : r.piMRightEquiv m = r.piMRight m := by rfl

theorem piMRightEquiv_symm_apply (r : InvolutiveNondegenerateYBESolution X) (u : X →₀ ℕ) :
    r.piMRightEquiv.symm u =
      MulOpposite.unop (r.structureMonoidOpEquiv.symm (r.swapConj.piMEquiv.symm u)) := by rfl

theorem structureMonoid_rightDvd_iff_piMRight_le (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.RightDvd b a ↔ r.piMRight a ≤ r.piMRight b := by
  have h1 : Monoid.RightDvd b a ↔ Monoid.LeftDvd (MulOpposite.op a) (MulOpposite.op b) :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨MulOpposite.op z, by rw [← MulOpposite.op_mul, hz]⟩,
     fun ⟨z, hz⟩ ↦ ⟨MulOpposite.unop z, by simpa using congr_arg MulOpposite.unop hz⟩⟩
  rw [h1, show Monoid.LeftDvd (MulOpposite.op a) (MulOpposite.op b) ↔
      Monoid.LeftDvd (r.structureMonoidOpEquiv (MulOpposite.op a))
        (r.structureMonoidOpEquiv (MulOpposite.op b)) from
    ⟨r.structureMonoidOpEquiv.toMonoidHom.map_leftDvd, fun h ↦ by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        r.structureMonoidOpEquiv.symm.toMonoidHom.map_leftDvd h⟩,
    structureMonoid_leftDvd_iff_piM_le, piMRight_def, piMRight_def]

end MonoidCocycle

section GaussianAndGroupOfFractions

variable {X : Type*}

theorem isLeftCancelMul_structureMonoid (r : InvolutiveNondegenerateYBESolution X) :
    IsLeftCancelMul (StructureMonoid r) := by
  refine ⟨fun a b c hab ↦ ?_⟩
  have hpi := congr_arg r.piM hab; rw [piM_mul, piM_mul] at hpi
  exact r.piMEquiv.injective
    (Finsupp.mapDomain_injective (r.lambdaMonoidHom a).injective (add_left_cancel hpi))

theorem isRightCancelMul_structureMonoid (r : InvolutiveNondegenerateYBESolution X) :
    IsRightCancelMul (StructureMonoid r) := by
  have _ := isLeftCancelMul_structureMonoid r.swapConj
  refine ⟨fun a b c hab ↦ ?_⟩; dsimp only at hab
  have hop : r.structureMonoidOpEquiv (MulOpposite.op a) *
      r.structureMonoidOpEquiv (MulOpposite.op b) =
      r.structureMonoidOpEquiv (MulOpposite.op a) *
      r.structureMonoidOpEquiv (MulOpposite.op c) := by
    rw [← map_mul, ← map_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, hab]
  exact MulOpposite.op_injective (r.structureMonoidOpEquiv.injective (mul_left_cancel hop))

theorem isCancelMul_structureMonoid (r : InvolutiveNondegenerateYBESolution X) :
    IsCancelMul (StructureMonoid r) :=
  have _ := isLeftCancelMul_structureMonoid r
  have _ := isRightCancelMul_structureMonoid r
  {}

theorem isAtomic_structureMonoid (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsAtomic (StructureMonoid r) :=
  Monoid.isAtomic_of_length_function (StructureMonoid.length (r := r))
    (fun _ _ ↦ StructureMonoid.length_mul _ _) (fun _ ↦ StructureMonoid.length_eq_zero_iff _)

theorem hasRightLcm_structureMonoid (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.HasRightLcm a b := by
  refine ⟨r.piMEquiv.symm (r.piM a ⊔ r.piM b), ?_, ?_, fun z haz hbz ↦ ?_⟩ <;>
    simp only [structureMonoid_leftDvd_iff_piM_le, piMEquiv_symm_apply, piM_theta] at *
  exacts [le_sup_left, le_sup_right, sup_le haz hbz]

theorem hasLeftGcd_structureMonoid (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.HasLeftGcd a b := by
  refine ⟨r.piMEquiv.symm (r.piM a ⊓ r.piM b), ?_, ?_, fun z hza hzb ↦ ?_⟩ <;>
    simp only [structureMonoid_leftDvd_iff_piM_le, piMEquiv_symm_apply, piM_theta] at *
  exacts [inf_le_left, inf_le_right, le_inf hza hzb]

theorem hasLeftLcm_structureMonoid (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.HasLeftLcm a b := by
  refine ⟨r.piMRightEquiv.symm (r.piMRight a ⊔ r.piMRight b), ?_, ?_, fun z hza hzb ↦ ?_⟩ <;>
    simp only [structureMonoid_rightDvd_iff_piMRight_le, ← piMRightEquiv_apply,
      Equiv.apply_symm_apply] at *
  exacts [le_sup_left, le_sup_right, sup_le hza hzb]

theorem hasRightGcd_structureMonoid (r : InvolutiveNondegenerateYBESolution X)
    (a b : StructureMonoid r) : Monoid.HasRightGcd a b := by
  refine ⟨r.piMRightEquiv.symm (r.piMRight a ⊓ r.piMRight b), ?_, ?_, fun z haz hbz ↦ ?_⟩ <;>
    simp only [structureMonoid_rightDvd_iff_piMRight_le, ← piMRightEquiv_apply,
      Equiv.apply_symm_apply] at *
  exacts [inf_le_left, inf_le_right, le_inf haz hbz]

theorem structureMonoid_isGaussianMonoid (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsGaussianMonoid (StructureMonoid r) := by
  rw [Monoid.isGaussianMonoid_iff]
  exact ⟨isAtomic_structureMonoid r, isCancelMul_structureMonoid r, fun a b ↦
    ⟨hasRightLcm_structureMonoid r a b, hasLeftLcm_structureMonoid r a b,
      hasLeftGcd_structureMonoid r a b, hasRightGcd_structureMonoid r a b⟩⟩

theorem ofMonoidHom_injective (r : InvolutiveNondegenerateYBESolution X) :
    Function.Injective (StructureGroup.ofMonoidHom r) := by
  have _ := isCancelMul_structureMonoid r
  rw [show (StructureGroup.ofMonoidHom r : StructureMonoid r → StructureGroup r) =
      StructureGroup.envelopingGroupEquiv r ∘ Semigroup.EnvelopingGroup.ofMonoidHom from
    funext fun m ↦ by simp only [Function.comp_apply,
      Semigroup.EnvelopingGroup.ofMonoidHom_apply, StructureGroup.envelopingGroupEquiv_of]]
  exact (StructureGroup.envelopingGroupEquiv r).injective.comp
    (Monoid.envelopingGroup_ofMonoidHom_injective (hasLeftLcm_structureMonoid r))

theorem exists_left_fraction_ofMonoidHom (r : InvolutiveNondegenerateYBESolution X)
    (g : StructureGroup r) :
    ∃ c d : StructureMonoid r,
      g = (StructureGroup.ofMonoidHom r c)⁻¹ * StructureGroup.ofMonoidHom r d := by
  let ι := StructureGroup.ofMonoidHom r
  let H : Subgroup (StructureGroup r) :=
    { carrier := {w | ∃ c d : StructureMonoid r, w = (ι c)⁻¹ * ι d}
      one_mem' := ⟨1, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
        rcases (hasLeftLcm_structureMonoid r d₁ c₂).isLeftLcm_leftLcm with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
        refine ⟨u * c₁, v * d₂, ?_⟩
        have hmid : ι d₁ * (ι c₂)⁻¹ = (ι u)⁻¹ * ι v := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← map_mul, hu.symm.trans hv, map_mul,
            mul_assoc, mul_inv_cancel, mul_one]
        rw [mul_assoc, ← mul_assoc (ι d₁), hmid, map_mul, map_mul, mul_inv_rev]
        simp only [mul_assoc]
      inv_mem' := by rintro _ ⟨c, d, rfl⟩; exact ⟨d, c, by simp⟩ }
  have htop : H = ⊤ := by
    rw [← top_le_iff, ← StructureGroup.closure_range_of r, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩; exact ⟨1, StructureMonoid.of r x, by simp [ι]⟩
  exact (htop.symm ▸ Subgroup.mem_top g : g ∈ H)

theorem structureGroup_isGroupOfFractions (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsGroupOfFractions (StructureMonoid r) (StructureGroup r) := by
  have hfrac := r.structureMonoid_isGaussianMonoid.isGroupOfFractions_envelopingGroup
  rw [Monoid.isGroupOfFractions_iff] at hfrac ⊢
  rcases hfrac with ⟨ι, hinj, hR, hL⟩
  let e := StructureGroup.envelopingGroupEquiv r
  refine ⟨e.toMonoidHom.comp ι, e.injective.comp hinj,
    fun g ↦ let ⟨a, b, hab⟩ := hR (e.symm g)
      ⟨a, b, by simpa [map_mul, map_inv] using congr_arg e hab⟩,
    fun g ↦ let ⟨c, d, hcd⟩ := hL (e.symm g)
      ⟨c, d, by simpa [map_mul, map_inv] using congr_arg e hcd⟩⟩

theorem structureGroup_isGaussianGroup (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsGaussianGroup (StructureGroup r) :=
  r.structureMonoid_isGaussianMonoid.isGaussianGroup_envelopingGroup.of_mulEquiv
    (StructureGroup.envelopingGroupEquiv r)

end GaussianAndGroupOfFractions

section GroupCocycle

variable {X : Type*}

private structure SemidirectIntPerm (X : Type*) where
  fst : FreeAbelianGroup X
  snd : Equiv.Perm X

private noncomputable instance instGroupSemidirectIntPerm : Group (SemidirectIntPerm X) where
  one := ⟨0, 1⟩; mul p q := ⟨p.fst + FreeAbelianGroup.map p.snd q.fst, p.snd * q.snd⟩
  inv p := ⟨-FreeAbelianGroup.map ((p.snd⁻¹ : Equiv.Perm X) : X → X) p.fst, p.snd⁻¹⟩
  mul_assoc p q s := by
    have hcomp : (p.snd * q.snd : Equiv.Perm X) = (p.snd : X → X) ∘ (q.snd : X → X) := rfl
    change (⟨p.fst + FreeAbelianGroup.map p.snd q.fst +
        FreeAbelianGroup.map (p.snd * q.snd) s.fst, (p.snd * q.snd) * s.snd⟩ :
        SemidirectIntPerm X) =
      ⟨p.fst + FreeAbelianGroup.map p.snd (q.fst + FreeAbelianGroup.map q.snd s.fst),
        p.snd * (q.snd * s.snd)⟩
    rw [hcomp, FreeAbelianGroup.map_comp_apply, map_add, add_assoc, mul_assoc]
  one_mul p := by
    change (⟨0 + FreeAbelianGroup.map (id : X → X) p.fst, 1 * p.snd⟩ : SemidirectIntPerm X) = p
    rw [FreeAbelianGroup.map_id_apply, zero_add, one_mul]
  mul_one p := by
    change (⟨p.fst + FreeAbelianGroup.map p.snd 0, p.snd * 1⟩ : SemidirectIntPerm X) = p
    rw [map_zero, add_zero, mul_one]
  inv_mul_cancel p := by
    change (⟨-FreeAbelianGroup.map ((p.snd⁻¹ : Equiv.Perm X) : X → X) p.fst +
        FreeAbelianGroup.map ((p.snd⁻¹ : Equiv.Perm X) : X → X) p.fst, p.snd⁻¹ * p.snd⟩ :
        SemidirectIntPerm X) = ⟨0, 1⟩
    rw [neg_add_cancel, inv_mul_cancel]

private noncomputable def piGHom (r : InvolutiveNondegenerateYBESolution X) :
    StructureGroup r →* SemidirectIntPerm X :=
  StructureGroup.toGroup (fun x ↦ ⟨FreeAbelianGroup.of x, r.leftPerm x⟩) fun x y ↦ by
    change (⟨FreeAbelianGroup.of x + FreeAbelianGroup.map (r.leftPerm x) (FreeAbelianGroup.of y),
        r.leftPerm x * r.leftPerm y⟩ : SemidirectIntPerm X) =
      ⟨FreeAbelianGroup.of (r (x, y)).1 +
          FreeAbelianGroup.map (r.leftPerm (r (x, y)).1) (FreeAbelianGroup.of (r (x, y)).2),
        r.leftPerm (r (x, y)).1 * r.leftPerm (r (x, y)).2⟩
    have h1 : r.leftPerm (r (x, y)).1 (r (x, y)).2 = x := by
      have h := r.rightPerm_eq_leftPerm_symm_leftPerm x y
      rw [r.rightPerm_apply, r.leftPerm_apply] at h
      simpa only [h] using (r.leftPerm (r (x, y)).1).apply_symm_apply x
    rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply, h1, r.leftPerm_apply x y,
      add_comm (FreeAbelianGroup.of x), r.leftPerm_mul_leftPerm x y]; rfl

private lemma piGHom_snd (r : InvolutiveNondegenerateYBESolution X) (g : StructureGroup r) :
    (piGHom r g).snd = r.lambdaGroupHom g := DFunLike.congr_fun
  (StructureGroup.ext fun x ↦ by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, piGHom, StructureGroup.toGroup_of,
      lambdaGroupHom_of] :
    ({ toFun := fun a ↦ (piGHom r a).snd, map_one' := by rw [map_one]; rfl
       map_mul' := fun _ _ ↦ by rw [map_mul]; rfl } : StructureGroup r →* Equiv.Perm X) =
      r.lambdaGroupHom) g

/-- The canonical 1-cocycle $\pi_G : G(X, r) \to \mathbb{Z}^{(X)}$. -/
noncomputable def piG (r : InvolutiveNondegenerateYBESolution X) (g : StructureGroup r) :
    FreeAbelianGroup X := (piGHom r g).fst

@[simp, grind =] theorem piG_one (r : InvolutiveNondegenerateYBESolution X) : r.piG 1 = 0 := by
  change (piGHom r 1).fst = 0; rw [map_one]; rfl

@[simp, grind =] theorem piG_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.piG (StructureGroup.of r x) = FreeAbelianGroup.of x := by
  change (piGHom r _).fst = _; simp only [piGHom, StructureGroup.toGroup_of]

@[simp, grind =] theorem piG_mul (r : InvolutiveNondegenerateYBESolution X)
    (g h : StructureGroup r) :
    r.piG (g * h) = r.piG g + FreeAbelianGroup.map (r.lambdaGroupHom g) (r.piG h) := by
  change (piGHom r (g * h)).fst = _; rw [map_mul]
  change (piGHom r g).fst + FreeAbelianGroup.map (piGHom r g).snd (piGHom r h).fst = _
  rw [piGHom_snd]; rfl

@[simp, grind =] theorem piG_inv (r : InvolutiveNondegenerateYBESolution X)
    (g : StructureGroup r) :
    r.piG g⁻¹ = -FreeAbelianGroup.map ((r.lambdaGroupHom g)⁻¹ : Equiv.Perm X) (r.piG g) := by
  change (piGHom r g⁻¹).fst = _; rw [map_inv]
  change -FreeAbelianGroup.map (((piGHom r g).snd⁻¹ : Equiv.Perm X) : X → X) (piGHom r g).fst = _
  rw [piGHom_snd]; rfl

private lemma equivFinsupp_freeAbelianGroup_map (f : X → X) (a : FreeAbelianGroup X) :
    FreeAbelianGroup.equivFinsupp X (FreeAbelianGroup.map f a) =
      Finsupp.mapDomain f (FreeAbelianGroup.equivFinsupp X a) :=
  DFunLike.congr_fun (FreeAbelianGroup.lift_ext
    ((FreeAbelianGroup.equivFinsupp X).toAddMonoidHom.comp (FreeAbelianGroup.map f))
    ((Finsupp.mapDomain.addMonoidHom f).comp (FreeAbelianGroup.equivFinsupp X).toAddMonoidHom)
    fun x ↦ by
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, FreeAbelianGroup.map_of_apply,
        FreeAbelianGroup.equivFinsupp_apply, FreeAbelianGroup.toFinsupp_of,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]) a

theorem equivFinsupp_piG_ofMonoidHom (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) :
    FreeAbelianGroup.equivFinsupp X (r.piG (StructureGroup.ofMonoidHom r m)) =
      (r.piM m).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero := by
  have hmem : m ∈ Submonoid.closure (Set.range (StructureMonoid.of r)) := by
    rw [StructureMonoid.closure_range_of]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨x, rfl⟩
    rw [StructureGroup.ofMonoidHom_of, piG_of, piM_of, FreeAbelianGroup.equivFinsupp_apply,
      FreeAbelianGroup.toFinsupp_of, Finsupp.mapRange_single]; rfl
  | one => rw [map_one, piG_one, map_zero, piM_one, Finsupp.mapRange_zero]
  | mul a b _ _ iha ihb =>
    rw [map_mul, piG_mul, map_add, equivFinsupp_freeAbelianGroup_map, iha, ihb,
      lambdaGroupHom_ofMonoidHom, piM_mul,
      Finsupp.mapDomain_mapRange _ _ _ Nat.cast_zero Nat.cast_add,
      Finsupp.mapRange_add Nat.cast_add]

@[simp, grind =] theorem piG_ofMonoidHom (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) : r.piG (StructureGroup.ofMonoidHom r m) =
      (FreeAbelianGroup.equivFinsupp X).symm
        ((r.piM m).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
  rw [← r.equivFinsupp_piG_ofMonoidHom m, AddEquiv.symm_apply_apply]

/-- Right-sided inverse map $\bar\theta : (X \to_0 \mathbb{N}) \to M(X, r)$. -/
noncomputable def thetaBar (r : InvolutiveNondegenerateYBESolution X) (u : X →₀ ℕ) :
    StructureMonoid r :=
  @dite _ (u = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hu ↦
    let y := (Finsupp.support_nonempty_iff.mpr hu).choose
    let a := (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
      r.toNondegenerateCycleSet.instIsNondegenerate).symm y
    thetaBar r (Finsupp.mapDomain (r.leftPerm a) (u - Finsupp.single y 1)) *
      StructureMonoid.of r a
termination_by degNat u
decreasing_by exact degNat_step_lt (Finsupp.support_nonempty_iff.mpr hu).choose_spec

@[simp, grind =] theorem thetaBar_zero (r : InvolutiveNondegenerateYBESolution X) :
    r.thetaBar 0 = 1 := by rw [thetaBar]; simp only [↓reduceDIte]

private lemma piM_inv_thetaBar_aux (r : InvolutiveNondegenerateYBESolution X) :
    ∀ (n : ℕ) (u : X →₀ ℕ), degNat u = n →
      Finsupp.mapDomain ((r.lambdaGroupHom (StructureGroup.ofMonoidHom r (r.thetaBar u)))⁻¹ :
          Equiv.Perm X) (r.piM (r.thetaBar u)) = u := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn; by_cases hu : u = 0
    · subst hu; rw [thetaBar_zero, piM_one, Finsupp.mapDomain_zero]
    let y := (Finsupp.support_nonempty_iff.mpr hu).choose
    have hy : y ∈ u.support := (Finsupp.support_nonempty_iff.mpr hu).choose_spec
    let a := (@CycleSet.sqEquiv X r.toNondegenerateCycleSet.toCycleSet
      r.toNondegenerateCycleSet.instIsNondegenerate).symm y
    let v := Finsupp.mapDomain (r.leftPerm a) (u - Finsupp.single y 1)
    have hleft_inv_a : ((r.leftPerm a)⁻¹ : Equiv.Perm X) a = y := by
      change r.sigmaPerm a a = y
      rw [show a = (r.rightPerm y).symm y from r.sqEquiv_toCycleSet_symm_apply y]
      exact r.sigmaPerm_rightPerm_symm_self y
    have hthetaBar : r.thetaBar u = r.thetaBar v * StructureMonoid.of r a := by
      conv_lhs => rw [thetaBar]
      simp only [hu, ↓reduceDIte]; rfl
    have ihv := ih (degNat v) (hn ▸ degNat_step_lt hy) v rfl
    rw [lambdaGroupHom_ofMonoidHom] at ihv ⊢
    have hcancel_v : Finsupp.mapDomain ((r.leftPerm a)⁻¹ : Equiv.Perm X) v =
        u - Finsupp.single y 1 := by
      dsimp only [v]; rw [← Finsupp.mapDomain_comp,
        show ((r.leftPerm a)⁻¹ : Equiv.Perm X) ∘ r.leftPerm a = id from
          funext (r.leftPerm a).symm_apply_apply, Finsupp.mapDomain_id]
    have hinv_self : ((r.lambdaMonoidHom (r.thetaBar v))⁻¹ : Equiv.Perm X)
        (r.lambdaMonoidHom (r.thetaBar v) a) = a := by
      rw [Equiv.Perm.inv_def]; exact Equiv.symm_apply_apply _ a
    rw [hthetaBar, piM_mul, piM_of, show (((r.lambdaMonoidHom (r.thetaBar v *
          StructureMonoid.of r a))⁻¹ : Equiv.Perm X) : X → X) =
        ((r.leftPerm a)⁻¹ : Equiv.Perm X) ∘
          ((r.lambdaMonoidHom (r.thetaBar v))⁻¹ : Equiv.Perm X) by
        rw [map_mul, lambdaMonoidHom_of, mul_inv_rev]; rfl,
      Finsupp.mapDomain_comp, Finsupp.mapDomain_add, ihv]
    simp only [Finsupp.mapDomain_single]
    rw [hinv_self, Finsupp.mapDomain_add, hcancel_v, Finsupp.mapDomain_single, hleft_inv_a]
    exact Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hy)

@[grind =] theorem piM_inv_thetaBar (r : InvolutiveNondegenerateYBESolution X) (u : X →₀ ℕ) :
    Finsupp.mapDomain ((r.lambdaGroupHom (StructureGroup.ofMonoidHom r (r.thetaBar u)))⁻¹ :
        Equiv.Perm X) (r.piM (r.thetaBar u)) = u := r.piM_inv_thetaBar_aux (degNat u) u rfl

theorem surjective_piG (r : InvolutiveNondegenerateYBESolution X) :
    Function.Surjective r.piG := by
  intro z
  let w := FreeAbelianGroup.equivFinsupp X z
  let u := w.mapRange Int.toNat rfl; let v := (-w).mapRange Int.toNat rfl
  let a := r.theta u
  let b := r.thetaBar (Finsupp.mapDomain ((r.lambdaMonoidHom a)⁻¹ : Equiv.Perm X) v)
  refine ⟨StructureGroup.ofMonoidHom r a * (StructureGroup.ofMonoidHom r b)⁻¹, ?_⟩
  apply (FreeAbelianGroup.equivFinsupp X).injective
  rw [piG_mul, map_add, equivFinsupp_freeAbelianGroup_map, piG_inv, map_neg,
    equivFinsupp_freeAbelianGroup_map, equivFinsupp_piG_ofMonoidHom,
    equivFinsupp_piG_ofMonoidHom, lambdaGroupHom_ofMonoidHom,
    show ∀ (f : X → X) (s : X →₀ ℤ), Finsupp.mapDomain f (-s) = -Finsupp.mapDomain f s from
      fun f s ↦ map_neg (Finsupp.mapDomain.addMonoidHom f) s,
    Finsupp.mapDomain_mapRange _ _ _ Nat.cast_zero Nat.cast_add, piM_inv_thetaBar,
    Finsupp.mapDomain_mapRange _ _ _ Nat.cast_zero Nat.cast_add, ← Finsupp.mapDomain_comp,
    show ((r.lambdaMonoidHom a : Equiv.Perm X) : X → X) ∘
        ((r.lambdaMonoidHom a)⁻¹ : Equiv.Perm X) = id from
      funext (r.lambdaMonoidHom a).apply_symm_apply, Finsupp.mapDomain_id]
  change (r.piM (r.theta u)).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero +
      (-(v.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)) = w
  rw [piM_theta]; ext x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.mapRange_apply, u, v]; omega

theorem injective_piG (r : InvolutiveNondegenerateYBESolution X) : Function.Injective r.piG := by
  intro g₁ g₂ hpi
  obtain ⟨c₁, d₁, rfl⟩ := r.exists_left_fraction_ofMonoidHom g₁
  obtain ⟨c₂, d₂, rfl⟩ := r.exists_left_fraction_ofMonoidHom g₂
  rcases (hasLeftLcm_structureMonoid r c₁ c₂).isLeftLcm_leftLcm with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
  let m := Monoid.leftLcm c₁ c₂; let ι := StructureGroup.ofMonoidHom r
  have hg₁ : (ι c₁)⁻¹ * ι d₁ = (ι m)⁻¹ * ι (u * d₁) := by
    rw [show m = u * c₁ from hu, map_mul, map_mul, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hg₂ : (ι c₂)⁻¹ * ι d₂ = (ι m)⁻¹ * ι (v * d₂) := by
    rw [show m = v * c₂ from hv, map_mul, map_mul, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [hg₁, hg₂] at hpi ⊢; rw [piG_mul, piG_mul] at hpi
  have hperm := congr_arg
    (FreeAbelianGroup.map ((r.lambdaGroupHom (ι m)⁻¹)⁻¹ : Equiv.Perm X)) (add_left_cancel hpi)
  rw [← FreeAbelianGroup.map_comp_apply, ← FreeAbelianGroup.map_comp_apply,
    show (((r.lambdaGroupHom (ι m)⁻¹)⁻¹ : Equiv.Perm X) : X → X) ∘
        (r.lambdaGroupHom (ι m)⁻¹ : Equiv.Perm X) = id from
      funext (r.lambdaGroupHom (ι m)⁻¹).symm_apply_apply,
    FreeAbelianGroup.map_id_apply, FreeAbelianGroup.map_id_apply] at hperm
  have hfin := congr_arg (FreeAbelianGroup.equivFinsupp X) hperm
  rw [equivFinsupp_piG_ofMonoidHom, equivFinsupp_piG_ofMonoidHom] at hfin
  rw [r.piMEquiv.injective (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective hfin)]

theorem bijective_piG (r : InvolutiveNondegenerateYBESolution X) : Function.Bijective r.piG :=
  ⟨r.injective_piG, r.surjective_piG⟩

/-- The canonical bijection $\pi_G : G(X, r) \simeq \mathbb{Z}^{(X)}$. -/
noncomputable def piGEquiv (r : InvolutiveNondegenerateYBESolution X) :
    StructureGroup r ≃ FreeAbelianGroup X := Equiv.ofBijective r.piG r.bijective_piG

@[simp, grind =] theorem piGEquiv_apply (r : InvolutiveNondegenerateYBESolution X)
    (g : StructureGroup r) : r.piGEquiv g = r.piG g := by rfl

@[simp, grind =] theorem piG_piGEquiv_symm (r : InvolutiveNondegenerateYBESolution X)
    (a : FreeAbelianGroup X) : r.piG (r.piGEquiv.symm a) = a := r.piGEquiv.apply_symm_apply a

@[simp, grind =] theorem piGEquiv_symm_zero (r : InvolutiveNondegenerateYBESolution X) :
    r.piGEquiv.symm 0 = 1 :=
  r.piGEquiv.injective (by rw [piGEquiv_apply, piG_piGEquiv_symm, piGEquiv_apply, piG_one])

@[simp, grind =] theorem piGEquiv_symm_of (r : InvolutiveNondegenerateYBESolution X) (x : X) :
    r.piGEquiv.symm (FreeAbelianGroup.of x) = StructureGroup.of r x :=
  r.piGEquiv.injective (by rw [piGEquiv_apply, piG_piGEquiv_symm, piGEquiv_apply, piG_of])

theorem structureGroup_of_injective (r : InvolutiveNondegenerateYBESolution X) :
    Function.Injective (StructureGroup.of r) := fun x y hxy ↦ by
  have h := congr_arg r.piG hxy; rw [piG_of, piG_of] at h
  exact FreeAbelianGroup.of_injective h

end GroupCocycle

end InvolutiveNondegenerateYBESolution

end YangBaxter

namespace LeftBrace

section StructureBraceSection

open scoped LeftBrace

/-- The structure brace $B(X, r)$ on $\mathbb{Z}^{(X)}$ with group operation transported from
$G(X, r)$ along $\pi_G$. -/
structure StructureBrace {X : Type*}
    (r : YangBaxter.InvolutiveNondegenerateYBESolution X) where
  /-- Construct an element of `StructureBrace r` from `FreeAbelianGroup X`. -/
  ofAdd ::
  /-- Extract the underlying element of `FreeAbelianGroup X`. -/
  toAdd : FreeAbelianGroup X

namespace StructureBrace

open YangBaxter.InvolutiveNondegenerateYBESolution
  (piG piGEquiv_apply piGEquiv_symm_zero piGEquiv_symm_of piG_mul piG_one piG_piGEquiv_symm
    lambdaGroupHom_of)

variable {X : Type*} {r : YangBaxter.InvolutiveNondegenerateYBESolution X}

@[ext] theorem ext {x y : StructureBrace r} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

instance instAddCommGroup : AddCommGroup (StructureBrace r) where
  zero := ofAdd 0; add x y := ofAdd (x.toAdd + y.toAdd); neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd); nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd); add_comm _ _ := ext (add_comm _ _)

noncomputable instance instGroup : Group (StructureBrace r) where
  one := ofAdd 0
  mul x y := ofAdd (r.piGEquiv (r.piGEquiv.symm x.toAdd * r.piGEquiv.symm y.toAdd))
  inv x := ofAdd (r.piGEquiv (r.piGEquiv.symm x.toAdd)⁻¹)
  mul_assoc x y z := ext (by
    change r.piGEquiv (r.piGEquiv.symm (r.piGEquiv _) * r.piGEquiv.symm z.toAdd) =
      r.piGEquiv (r.piGEquiv.symm x.toAdd * r.piGEquiv.symm (r.piGEquiv _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc])
  one_mul x := ext (by
    change r.piGEquiv (r.piGEquiv.symm 0 * r.piGEquiv.symm x.toAdd) = x.toAdd
    rw [piGEquiv_symm_zero, one_mul, Equiv.apply_symm_apply])
  mul_one x := ext (by
    change r.piGEquiv (r.piGEquiv.symm x.toAdd * r.piGEquiv.symm 0) = x.toAdd
    rw [piGEquiv_symm_zero, mul_one, Equiv.apply_symm_apply])
  inv_mul_cancel x := ext (by
    change r.piGEquiv (r.piGEquiv.symm (r.piGEquiv _) * r.piGEquiv.symm x.toAdd) = 0
    rw [Equiv.symm_apply_apply, inv_mul_cancel, piGEquiv_apply, piG_one])

instance instInhabited : Inhabited (StructureBrace r) := ⟨0⟩

@[simp] theorem toAdd_ofAdd (a : FreeAbelianGroup X) :
    (ofAdd a : StructureBrace r).toAdd = a := by rfl

@[simp] theorem ofAdd_toAdd (x : StructureBrace r) : ofAdd x.toAdd = x := by rfl

@[simp, grind =] theorem toAdd_zero : (0 : StructureBrace r).toAdd = 0 := by rfl

@[grind =] theorem toAdd_one : (1 : StructureBrace r).toAdd = 0 := by rfl

@[simp, grind =] theorem toAdd_add (x y : StructureBrace r) :
    (x + y).toAdd = x.toAdd + y.toAdd := by rfl

@[simp, grind =] theorem toAdd_neg (x : StructureBrace r) : (-x).toAdd = -x.toAdd := by rfl

@[simp, grind =] theorem toAdd_sub (x y : StructureBrace r) :
    (x - y).toAdd = x.toAdd - y.toAdd := by rfl

@[simp, grind =] theorem toAdd_nsmul (n : ℕ) (x : StructureBrace r) :
    (n • x).toAdd = n • x.toAdd := by rfl

@[simp, grind =] theorem toAdd_zsmul (n : ℤ) (x : StructureBrace r) :
    (n • x).toAdd = n • x.toAdd := by rfl

@[simp, grind =] theorem toAdd_mul (x y : StructureBrace r) :
    (x * y).toAdd = r.piG (r.piGEquiv.symm x.toAdd * r.piGEquiv.symm y.toAdd) := by rfl

@[simp, grind =] theorem toAdd_inv (x : StructureBrace r) :
    x⁻¹.toAdd = r.piG (r.piGEquiv.symm x.toAdd)⁻¹ := by rfl

noncomputable instance instLeftBrace : LeftBrace (StructureBrace r) where
  mul_add_add_self a b c := ext (by
    have hmul : ∀ u v : StructureBrace r, (u * v).toAdd = u.toAdd +
        FreeAbelianGroup.map (r.lambdaGroupHom (r.piGEquiv.symm u.toAdd)) v.toAdd := fun u v ↦ by
      rw [toAdd_mul, piG_mul, piG_piGEquiv_symm, piG_piGEquiv_symm]
    rw [toAdd_add, toAdd_add, hmul a (b + c), hmul a b, hmul a c, toAdd_add, map_add]; abel)

variable (r) in
/-- Additive isomorphism `StructureBrace r ≃+ FreeAbelianGroup X`. -/
def addEquiv : StructureBrace r ≃+ FreeAbelianGroup X where
  toFun := toAdd; invFun := ofAdd; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =] theorem addEquiv_apply (x : StructureBrace r) : addEquiv r x = x.toAdd := by rfl

@[simp, grind =] theorem addEquiv_symm_apply (a : FreeAbelianGroup X) :
    (addEquiv r).symm a = ofAdd a := by rfl

variable (r) in
/-- Multiplicative isomorphism `StructureBrace r ≃* StructureGroup r` induced by `r.piGEquiv`. -/
noncomputable def mulEquiv : StructureBrace r ≃* YangBaxter.StructureGroup r where
  toFun x := r.piGEquiv.symm x.toAdd; invFun g := ofAdd (r.piG g)
  left_inv x := ext (r.piG_piGEquiv_symm x.toAdd); right_inv g := r.piGEquiv.symm_apply_apply g
  map_mul' x y := by rw [toAdd_mul, ← r.piGEquiv_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem mulEquiv_apply (x : StructureBrace r) :
    mulEquiv r x = r.piGEquiv.symm x.toAdd := by rfl

@[simp, grind =] theorem mulEquiv_symm_apply (g : YangBaxter.StructureGroup r) :
    (mulEquiv r).symm g = ofAdd (r.piG g) := by rfl

/-- Canonical embedding $X \to B(X, r)$ sending $x \mapsto e_x$. -/
def of (x : X) : StructureBrace r := ofAdd (FreeAbelianGroup.of x)

theorem of_def (x : X) : (of x : StructureBrace r) = ofAdd (FreeAbelianGroup.of x) := by rfl

@[simp, grind =] theorem toAdd_of (x : X) :
    (of x : StructureBrace r).toAdd = FreeAbelianGroup.of x := by rfl

@[grind =] theorem mulEquiv_of (x : X) :
    mulEquiv r (of x) = YangBaxter.StructureGroup.of r x := by
  rw [mulEquiv_apply, toAdd_of, piGEquiv_symm_of]

theorem of_injective : Function.Injective (of (r := r)) :=
  fun _ _ h ↦ FreeAbelianGroup.of_injective (congr_arg toAdd h)

theorem toAdd_lambda (a b : StructureBrace r) : (LeftBrace.lambda a b).toAdd =
    FreeAbelianGroup.map (r.lambdaGroupHom (mulEquiv r a)) b.toAdd := by
  rw [LeftBrace.lambda_apply, toAdd_add, toAdd_neg, toAdd_mul, piG_mul, piG_piGEquiv_symm,
    piG_piGEquiv_symm, mulEquiv_apply, neg_add_cancel_left]

@[simp, grind =] theorem lambda_apply_of (a : StructureBrace r) (x : X) :
    LeftBrace.lambda a (of x : StructureBrace r) = of (r.lambdaGroupHom (mulEquiv r a) x) :=
  ext (by rw [toAdd_lambda, toAdd_of, FreeAbelianGroup.map_of_apply, toAdd_of])

@[grind =] theorem lambda_of (x y : X) :
    LeftBrace.lambda (of x : StructureBrace r) (of y) = of (r.leftPerm x y) := by
  rw [lambda_apply_of, mulEquiv_of, lambdaGroupHom_of]

theorem neg_of_inv_eq_of_sqMap (x : X) : -(of x : StructureBrace r)⁻¹ = of (r.sigmaPerm x x) := by
  have h1 : -(of x : StructureBrace r)⁻¹ = LeftBrace.lambda (of x)⁻¹ (of x) := by
    conv_lhs => rw [LeftBrace.inv_eq_neg_lambda_inv, neg_neg]
  rw [h1, lambda_apply_of, map_inv, mulEquiv_of, map_inv, lambdaGroupHom_of]; rfl

private lemma range_invariant (p : Set.range (of (r := r)) × Set.range (of (r := r))) :
    (LeftBrace.toInvolutiveNondegenerateYBESolution (StructureBrace r) (p.1.1, p.2.1)).1 ∈
        Set.range (of (r := r)) ∧
      (LeftBrace.toInvolutiveNondegenerateYBESolution (StructureBrace r) (p.1.1, p.2.1)).2 ∈
        Set.range (of (r := r)) := by
  rcases p.1.2 with ⟨x, hx⟩; rcases p.2.2 with ⟨y, hy⟩
  rw [← hx, ← hy, LeftBrace.toInvolutiveNondegenerateYBESolution_apply, lambda_of,
    lambda_apply_of, map_inv, mulEquiv_of, map_inv, lambdaGroupHom_of]
  exact ⟨⟨r.leftPerm x y, rfl⟩, ⟨(r.leftPerm (r.leftPerm x y)).symm x, rfl⟩⟩

variable (r) in
/-- Restricted Yang--Baxter solution on `Set.range (StructureBrace.of (r := r))`. -/
noncomputable def rangeSol :
    Set.range (of (r := r)) × Set.range (of (r := r)) →
      Set.range (of (r := r)) × Set.range (of (r := r)) := fun p ↦
  let q := LeftBrace.toInvolutiveNondegenerateYBESolution (StructureBrace r) (p.1.1, p.2.1)
  (⟨q.1, (range_invariant p).1⟩, ⟨q.2, (range_invariant p).2⟩)

@[simp, grind =] theorem rangeSol_fst_coe
    (p : Set.range (of (r := r)) × Set.range (of (r := r))) :
    ((rangeSol r p).1 : StructureBrace r) =
      (LeftBrace.toInvolutiveNondegenerateYBESolution (StructureBrace r) (p.1.1, p.2.1)).1 := by
  rfl

@[simp, grind =] theorem rangeSol_snd_coe
    (p : Set.range (of (r := r)) × Set.range (of (r := r))) :
    ((rangeSol r p).2 : StructureBrace r) =
      (LeftBrace.toInvolutiveNondegenerateYBESolution (StructureBrace r) (p.1.1, p.2.1)).2 := by
  rfl

theorem rangeSol_of_of (x y : X) :
    rangeSol r (⟨of x, x, rfl⟩, ⟨of y, y, rfl⟩) =
      (⟨of (r (x, y)).1, (r (x, y)).1, rfl⟩, ⟨of (r (x, y)).2, (r (x, y)).2, rfl⟩) := by
  apply Prod.ext <;> apply Subtype.ext
  · rw [rangeSol_fst_coe, LeftBrace.toInvolutiveNondegenerateYBESolution_apply, lambda_of]; rfl
  · rw [rangeSol_snd_coe, LeftBrace.toInvolutiveNondegenerateYBESolution_apply, lambda_of,
      lambda_apply_of, map_inv, mulEquiv_of, map_inv, lambdaGroupHom_of]
    change of ((r.leftPerm (r.leftPerm x y)).symm x) = of (r (x, y)).2
    rw [← r.rightPerm_eq_leftPerm_symm_leftPerm x y]; rfl

variable (r) in
/-- Realization of $(X, r)$ as `rangeSol r` on `Set.range (StructureBrace.of (r := r))`. -/
noncomputable def solEquivRange : YangBaxter.SolEquiv r (rangeSol r) where
  toEquiv := Equiv.ofInjective (of (r := r)) of_injective
  map_sol x y := by
    change rangeSol r (⟨of x, x, rfl⟩, ⟨of y, y, rfl⟩) = _; exact rangeSol_of_of x y

@[simp, grind =] theorem solEquivRange_apply (x : X) :
    (solEquivRange r x : StructureBrace r) = of x := by rfl

@[simp, grind =] theorem solEquivRange_symm_apply_of (x : X) :
    (solEquivRange r).symm ⟨of x, x, rfl⟩ = x := (solEquivRange r).symm_apply_apply x

end StructureBrace

end StructureBraceSection

end LeftBrace

namespace YangBaxter

namespace CycleSet

section RetractionNondegeneracy

open scoped LeftBrace
open LeftBrace (StructureBrace)
open LeftBrace.StructureBrace
  (of of_injective toAdd toAdd_lambda toAdd_of mulEquiv mulEquiv_of lambda_apply_of
    neg_of_inv_eq_of_sqMap)

private lemma lambda_eq_id_of_of_mem {X : Type*} (r : InvolutiveNondegenerateYBESolution X)
    {c : StructureBrace r} (hc : ∀ z : X, LeftBrace.lambda c (of z) = of z) :
    c ∈ LeftBrace.socle (StructureBrace r) := by
  rw [LeftBrace.mem_socle_iff_lambda_apply]; intro w; apply LeftBrace.StructureBrace.ext
  have hperm : r.lambdaGroupHom (mulEquiv r c) = 1 := by
    ext z; have hz := congr_arg toAdd (hc z)
    rw [toAdd_lambda, toAdd_of, FreeAbelianGroup.map_of_apply] at hz
    exact FreeAbelianGroup.of_injective hz
  rw [toAdd_lambda, hperm, Equiv.Perm.coe_one, FreeAbelianGroup.map_id_apply]

private lemma sigma_eq_iff_neg_of_add_of_mem_socle {X : Type*} [CycleSet X] [IsNondegenerate X]
    {x y : X} :
    let r := (⟨‹CycleSet X›, IsNondegenerate.bijective_sqMap⟩ :
      NondegenerateCycleSet X).toInvolutiveNondegenerateYBESolution
    sigma x = sigma y ↔
      -(of x : StructureBrace r) + of y ∈ LeftBrace.socle (StructureBrace r) := by
  intro r
  have hl : ∀ u : X, r.leftPerm u = (sigma u).symm := fun u ↦ Equiv.ext fun w ↦ by
    rw [r.leftPerm_apply, NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution_apply]
  have hact : ∀ u v z : X,
      LeftBrace.lambda ((of u : StructureBrace r)⁻¹ * of v) (of z) =
        of ((sigma u * (sigma v).symm) z) := fun u v z ↦ by
    rw [lambda_apply_of, map_mul, map_inv, mulEquiv_of, mulEquiv_of, map_mul, map_inv,
      InvolutiveNondegenerateYBESolution.lambdaGroupHom_of,
      InvolutiveNondegenerateYBESolution.lambdaGroupHom_of, hl u, hl v]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_inv, Equiv.symm_symm]
  rw [← LeftBrace.inv_mul_mem_iff_neg_add_mem (LeftBrace.socle (StructureBrace r))]
  refine ⟨fun h ↦ lambda_eq_id_of_of_mem r fun z ↦ by rw [hact, h]; simp, fun h ↦ ?_⟩
  rw [LeftBrace.mem_socle_iff_lambda_apply] at h; ext z
  have hz := h (of (sigma y z)); rw [hact] at hz
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply] using
    of_injective hz

/-- For every non-degenerate cycle set $X$ (of arbitrary cardinality), $\mathrm{Ret}(X)$ is
non-degenerate. -/
theorem isNondegenerate_ret_of_isNondegenerate {X : Type*} [CycleSet X] [IsNondegenerate X] :
    IsNondegenerate (Ret X) := by
  have hsurj : Function.Surjective (retMk (X := X)) := fun q ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q; exact ⟨x, by rw [retMk_def]; exact hx⟩
  rw [isNondegenerate_iff]; refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj q₁; obtain ⟨y, rfl⟩ := hsurj q₂
    rw [sqMap_retMk, sqMap_retMk, retMk_eq_iff] at hq; rw [retMk_eq_iff]
    let r := (⟨‹CycleSet X›, IsNondegenerate.bijective_sqMap⟩ :
      NondegenerateCycleSet X).toInvolutiveNondegenerateYBESolution
    let S := LeftBrace.socle (StructureBrace r)
    have hsq_mem : -(of (sqMap X x) : StructureBrace r) + of (sqMap X y) ∈ S :=
      sigma_eq_iff_neg_of_add_of_mem_socle.mp hq
    have hof_sq : ∀ u : X, (of (sqMap X u) : StructureBrace r) = -(of u)⁻¹ := fun u ↦ by
      have hsig : r.sigmaPerm u u = sqMap X u := by
        apply (r.leftPerm u).injective; rw [r.leftPerm_sigmaPerm]
        exact ((r.leftPerm_apply u (sqMap X u)).trans (by
          rw [NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution_apply, sqMap_apply,
            Equiv.symm_apply_apply])).symm
      rw [← hsig]; exact (neg_of_inv_eq_of_sqMap (r := r) u).symm
    rw [hof_sq x, hof_sq y] at hsq_mem
    have hneg_add : -(of y : StructureBrace r)⁻¹ + (of x)⁻¹ ∈ S := by
      convert hsq_mem using 1; abel
    have hmul_inv : (of y : StructureBrace r) * (of x)⁻¹ ∈ S := by
      simpa only [inv_inv] using (LeftBrace.inv_mul_mem_iff_neg_add_mem S).mpr hneg_add
    have hxy_mul : (of x : StructureBrace r)⁻¹ * of y ∈ S := by
      simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
        LeftBrace.instNormalSocle.conj_mem _ hmul_inv (of x)⁻¹
    exact sigma_eq_iff_neg_of_add_of_mem_socle.mpr
      ((LeftBrace.inv_mul_mem_iff_neg_add_mem S).mp hxy_mul)
  · obtain ⟨y, rfl⟩ := hsurj q; refine ⟨retMk ((sqEquiv X).symm y), ?_⟩
    rw [sqMap_retMk, sqMap_apply, sigma_sqEquiv_symm]

end RetractionNondegeneracy

end CycleSet

namespace InvolutiveNondegenerateYBESolution

section FiniteGarside

private noncomputable def onesFinsupp (X : Type*) [Finite X] : X →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ 1

variable {X : Type*} [Finite X]

private lemma onesFinsupp_apply (x : X) : onesFinsupp X x = 1 := by rfl

/-- The canonical Garside element $\Delta = \pi_M^{-1}(1_X) \in M(X, r)$ for finite $X$. -/
noncomputable def garsideDelta (r : InvolutiveNondegenerateYBESolution X) : StructureMonoid r :=
  r.piMEquiv.symm (onesFinsupp X)

@[grind =] theorem piM_garsideDelta (r : InvolutiveNondegenerateYBESolution X) :
    r.piM r.garsideDelta = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := r.piM_theta (onesFinsupp X)

@[simp, grind =] theorem piM_garsideDelta_apply (r : InvolutiveNondegenerateYBESolution X)
    (x : X) : r.piM r.garsideDelta x = 1 := by
  rw [piM_garsideDelta, Finsupp.coe_equivFunOnFinite_symm]

private lemma piM_le_ones_imp_piMRight_le_ones (r : InvolutiveNondegenerateYBESolution X)
    {m : StructureMonoid r} (h : r.piM m ≤ onesFinsupp X) :
    r.piMRight m ≤ onesFinsupp X := by
  classical
  by_contra hnot; rw [Finsupp.le_def] at hnot; push Not at hnot
  rcases hnot with ⟨x, hx⟩; rw [onesFinsupp_apply] at hx
  let a := (r.rightPerm x).symm x; let n := StructureMonoid.of r a * StructureMonoid.of r x
  have hpiMR_n : r.piMRight n = Finsupp.single x 2 := by
    rw [piMRight_mul, piMRight_of, piMRight_of, structureMonoidOpEquiv_op_of, lambdaMonoidHom_of,
      swapConj_leftPerm, Finsupp.mapDomain_single, (r.rightPerm x).apply_symm_apply x]
    ext z; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  obtain ⟨q, hq⟩ := (r.structureMonoid_rightDvd_iff_piMRight_le n m).mpr
    (by rw [hpiMR_n, Finsupp.single_le_iff]; omega)
  have hpiM_n : r.piM n = Finsupp.single a 2 := by
    dsimp only [n]; rw [piM_mul, piM_of, piM_of, lambdaMonoidHom_of, Finsupp.mapDomain_single,
      show r.leftPerm a x = a by rw [← r.sigmaPerm_rightPerm_symm_self x, r.leftPerm_sigmaPerm]]
    ext z; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hy := Finsupp.le_def.mp h (r.lambdaMonoidHom q a)
  rw [hq, piM_mul, hpiM_n, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_eq_same,
    onesFinsupp_apply] at hy; omega

omit [Finite X] in
private lemma structureMonoid_doubleOp_piMRight (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) :
    r.swapConj.piMRight (r.structureMonoidOpEquiv (MulOpposite.op m)) = r.piM m := by
  let φ : StructureMonoid r →* StructureMonoid r.swapConj.swapConj :=
    StructureMonoid.lift (StructureMonoid.of r.swapConj.swapConj) fun x y ↦ by
      simpa only [swapConj_swapConj] using StructureMonoid.of_mul_of_eq r.swapConj.swapConj x y
  have hdouble :
      doubleUnopHom (structureMonoidToSwapOp r) (structureMonoidToSwapOp r.swapConj) = φ :=
    StructureMonoid.ext fun x ↦ by
      simp only [doubleUnopHom, MonoidHom.coe_mk, OneHom.coe_mk, structureMonoidToSwapOp,
        φ, StructureMonoid.lift_of, MulOpposite.unop_op]
  have hlam : r.swapConj.swapConj.lambdaMonoidHom.comp φ = r.lambdaMonoidHom :=
    StructureMonoid.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, φ, StructureMonoid.lift_of, lambdaMonoidHom_of,
        swapConj_leftPerm, swapConj_rightPerm]
  rw [piMRight_def, show r.swapConj.structureMonoidOpEquiv
      (MulOpposite.op (r.structureMonoidOpEquiv (MulOpposite.op m))) = φ m from
    DFunLike.congr_fun hdouble m]
  have hmem : m ∈ Submonoid.closure (Set.range (StructureMonoid.of r)) := by
    rw [StructureMonoid.closure_range_of]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨x, rfl⟩; dsimp only [φ]; rw [StructureMonoid.lift_of, piM_of, piM_of]
  | one => rw [map_one, piM_one, piM_one]
  | mul a b _ _ iha ihb =>
    rw [map_mul, piM_mul, piM_mul, ← DFunLike.congr_fun hlam a, MonoidHom.comp_apply, iha, ihb]

theorem piM_le_ones_iff_piMRight_le_ones (r : InvolutiveNondegenerateYBESolution X)
    (m : StructureMonoid r) :
    (∀ x : X, r.piM m x ≤ 1) ↔ (∀ x : X, r.piMRight m x ≤ 1) := by
  have hiff (a : StructureMonoid r) : r.piM a ≤ onesFinsupp X ↔ ∀ x, r.piM a x ≤ 1 :=
    Finsupp.le_def
  have hiffR (a : StructureMonoid r) : r.piMRight a ≤ onesFinsupp X ↔ ∀ x, r.piMRight a x ≤ 1 :=
    Finsupp.le_def
  rw [← hiff, ← hiffR]
  refine ⟨r.piM_le_ones_imp_piMRight_le_ones, fun hR ↦ ?_⟩
  simpa only [r.structureMonoid_doubleOp_piMRight m] using
    r.swapConj.piM_le_ones_imp_piMRight_le_ones
      (m := r.structureMonoidOpEquiv (MulOpposite.op m)) hR

@[grind =] theorem piMRight_garsideDelta (r : InvolutiveNondegenerateYBESolution X) :
    r.piMRight r.garsideDelta = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 := by
  have hle : r.piMRight r.garsideDelta ≤ onesFinsupp X := Finsupp.le_def.mpr
    ((r.piM_le_ones_iff_piMRight_le_ones r.garsideDelta).mp fun x ↦ by
      rw [piM_garsideDelta_apply])
  have hsum : degNat (r.piMRight r.garsideDelta) = degNat (onesFinsupp X) := by
    change (r.piMRight r.garsideDelta).sum (fun _ k ↦ k) = (onesFinsupp X).sum (fun _ k ↦ k)
    rw [r.piMRight_sum_eq_length, ← r.piM_sum_eq_length, piM_garsideDelta]; rfl
  have hdiff_deg : degNat (onesFinsupp X - r.piMRight r.garsideDelta) = 0 := by
    have hdeg := congr_arg degNat (add_tsub_cancel_of_le hle)
    rw [degNat_add, hsum] at hdeg; omega
  change r.piMRight r.garsideDelta = onesFinsupp X
  rw [← add_tsub_cancel_of_le hle, (degNat_eq_zero_iff _).mp hdiff_deg, add_zero]

@[simp, grind =] theorem piMRight_garsideDelta_apply (r : InvolutiveNondegenerateYBESolution X)
    (x : X) : r.piMRight r.garsideDelta x = 1 := by
  rw [piMRight_garsideDelta, Finsupp.coe_equivFunOnFinite_symm]

theorem isBalanced_garsideDelta (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsBalanced r.garsideDelta := by
  rw [Monoid.isBalanced_iff]; ext m
  rw [Monoid.mem_leftDivisors_iff, Monoid.mem_rightDivisors_iff,
    r.structureMonoid_leftDvd_iff_piM_le, r.structureMonoid_rightDvd_iff_piMRight_le,
    Finsupp.le_def, Finsupp.le_def]
  simp only [piM_garsideDelta_apply, piMRight_garsideDelta_apply,
    r.piM_le_ones_iff_piMRight_le_ones m]

theorem finite_leftDivisors_garsideDelta (r : InvolutiveNondegenerateYBESolution X) :
    (Monoid.leftDivisors r.garsideDelta).Finite := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let f : Finset X → (X →₀ ℕ) := fun s ↦ ∑ x ∈ s, Finsupp.single x 1
  have hsub : {u : X →₀ ℕ | u ≤ onesFinsupp X} ⊆ Set.range f := fun u hu ↦ by
    refine ⟨u.support, ?_⟩; ext x; rw [Finset.sum_apply']
    by_cases hx : x ∈ u.support
    · have hux : u x = 1 := by
        have h1 : u x ≤ 1 := hu x
        have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx); omega
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ Finsupp.single_eq_of_ne hyx.symm)
        (fun hnx ↦ absurd hx hnx), Finsupp.single_eq_same, hux]
    · rw [Finsupp.notMem_support_iff.mp hx]
      exact Finset.sum_eq_zero fun y hy ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hx hy)
  rw [show Monoid.leftDivisors r.garsideDelta = r.piMEquiv ⁻¹' {u | u ≤ onesFinsupp X} from by
    ext m; rw [Monoid.mem_leftDivisors_iff, r.structureMonoid_leftDvd_iff_piM_le,
      Set.mem_preimage, Set.mem_ofPred_eq, piMEquiv_apply, piM_garsideDelta]; rfl]
  exact ((Set.finite_range f).subset hsub).preimage r.piMEquiv.injective.injOn

theorem closure_leftDivisors_garsideDelta (r : InvolutiveNondegenerateYBESolution X) :
    Submonoid.closure (Monoid.leftDivisors r.garsideDelta) = ⊤ := by
  rw [← top_le_iff, ← StructureMonoid.closure_range_of r]
  refine Submonoid.closure_mono ?_; rintro _ ⟨x, rfl⟩
  rw [Monoid.mem_leftDivisors_iff, r.structureMonoid_leftDvd_iff_piM_le, piM_of,
    Finsupp.single_le_iff, piM_garsideDelta_apply]

theorem structureMonoid_isGarsideMonoid (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsGarsideMonoid (StructureMonoid r) := by
  rw [Monoid.isGarsideMonoid_iff]
  exact ⟨r.structureMonoid_isGaussianMonoid, r.garsideDelta, r.isBalanced_garsideDelta,
    r.finite_leftDivisors_garsideDelta, r.closure_leftDivisors_garsideDelta⟩

theorem structureGroup_isGarsideGroup (r : InvolutiveNondegenerateYBESolution X) :
    Monoid.IsGarsideGroup (StructureGroup r) :=
  Monoid.isGarsideGroup_of_exists r.structureMonoid_isGarsideMonoid
    r.structureGroup_isGroupOfFractions

end FiniteGarside
end InvolutiveNondegenerateYBESolution
end YangBaxter

section ConcreteWitnesses

namespace LeftBrace

open scoped LeftBrace
open YangBaxter.InvolutiveNondegenerateYBESolution
  (leftPerm_apply lambdaGroupHom_of structureMonoid_isGarsideMonoid structureGroup_isGarsideGroup)

theorem structureBrace_zmod4_not_isTrivial :
    ¬ IsTrivial (StructureBrace (toInvolutiveNondegenerateYBESolution ZMod4LeftBrace)) := by
  intro h
  have h13 := StructureBrace.of_injective <| by
    simpa only [StructureBrace.lambda_of] using (isTrivial_iff_lambda_eq_one.mp h)
      (StructureBrace.of (ZMod4LeftBrace.mk 1)) (StructureBrace.of (ZMod4LeftBrace.mk 1))
  change (toInvolutiveNondegenerateYBESolution ZMod4LeftBrace).leftPerm
    (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1) = ZMod4LeftBrace.mk 1 at h13
  rw [leftPerm_apply, toInvolutiveNondegenerateYBESolution_apply,
    ZMod4LeftBrace.lambda_mk1_mk1] at h13
  exact ZMod4LeftBrace.lambda_mk1_mk1_ne (ZMod4LeftBrace.lambda_mk1_mk1.trans h13)

theorem structureMonoid_zmod4_isGarsideMonoid : Monoid.IsGarsideMonoid
    (YangBaxter.StructureMonoid (toInvolutiveNondegenerateYBESolution ZMod4LeftBrace)) :=
  structureMonoid_isGarsideMonoid _

theorem structureGroup_zmod4_isGarsideGroup : Monoid.IsGarsideGroup
    (YangBaxter.StructureGroup (toInvolutiveNondegenerateYBESolution ZMod4LeftBrace)) :=
  structureGroup_isGarsideGroup _

theorem structureBrace_trivialFin2_isTrivial : IsTrivial (StructureBrace
    (YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution
      ⟨YangBaxter.CycleSet.trivial (Fin 2), Function.bijective_id⟩)) := by
  let r := YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution
    ⟨YangBaxter.CycleSet.trivial (Fin 2), Function.bijective_id⟩
  rw [isTrivial_iff_lambda_eq_one]; intro a b
  have hhom : r.lambdaGroupHom = 1 := YangBaxter.StructureGroup.ext fun x ↦ by
    rw [lambdaGroupHom_of, MonoidHom.one_apply]; ext y; rfl
  apply StructureBrace.ext; rw [StructureBrace.toAdd_lambda, hhom, MonoidHom.one_apply,
    Equiv.Perm.coe_one, FreeAbelianGroup.map_id_apply]

theorem structureMonoid_trivialFin2_isGarsideMonoid : Monoid.IsGarsideMonoid
    (YangBaxter.StructureMonoid
      (YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution
        ⟨YangBaxter.CycleSet.trivial (Fin 2), Function.bijective_id⟩)) :=
  structureMonoid_isGarsideMonoid _

theorem structureGroup_trivialFin2_isGarsideGroup : Monoid.IsGarsideGroup
    (YangBaxter.StructureGroup
      (YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution
        ⟨YangBaxter.CycleSet.trivial (Fin 2), Function.bijective_id⟩)) :=
  structureGroup_isGarsideGroup _

end LeftBrace

namespace YangBaxter.CycleSet

theorem exists_infinite_isNondegenerate_ret :
    ∃ (X : Type) (inst : CycleSet X) (_ : @IsNondegenerate X inst),
      Infinite (Ret X) ∧ IsNondegenerate (Ret X) := by
  let G := TrivialLeftBrace ℤ; let _ : CycleSet (G × G) := LeftBrace.sqDoubleCycleSet G
  have _ : IsNondegenerate (G × G) := LeftBrace.isNondegenerate_sqDoubleCycleSet G
  have hinf : Infinite (Ret (G × G)) := (Equiv.infinite_iff
    ((LeftBrace.sqDoubleRetEquiv G).toEquiv.trans (TrivialLeftBrace.equiv ℤ))).mpr inferInstance
  exact ⟨G × G, inferInstance, inferInstance, hinf, isNondegenerate_ret_of_isNondegenerate⟩

end YangBaxter.CycleSet

end ConcreteWitnesses
