module

public import PaperLib.Algebra.LeftBrace.Basic
public import PaperLib.Algebra.LeftBrace.CycleSet

import PaperLib.Algebra.LeftBrace.CycleSetBridge
import Mathlib.Data.ZMod.Basic

/-!
# Involutive Yang--Baxter Groups and the Cedó--Jespers--del Río Theorem

This module defines the permutation group $\mathcal{G}(X, r)$ of an involutive non-degenerate
set-theoretic solution $(X, r)$ of the Yang--Baxter equation, defines involutive Yang--Baxter
groups (`Group.IsIYBGroup`), and proves the forward direction of the Cedó--Jespers--del Río
characterization (`LeftBrace.isIYBGroup`): the multiplicative group of every finite left brace is
an $\mathrm{IYB}$-group.

## Main declarations

- `YangBaxter.InvolutiveNondegenerateYBESolution.permGroup`: the permutation group
  $\mathcal{G}(X, r) = \langle \lambda_x \mid x \in X \rangle \le \mathrm{Sym}(X)$.
- `Group.IsIYBGroup`: predicate asserting that a finite group $G$ is isomorphic to
  $\mathcal{G}(X, r)$ for some finite nonempty involutive non-degenerate Yang--Baxter solution
  $(X, r)$.
- `Group.IsIYBGroup.of_mulEquiv`, `Group.isIYBGroup_congr`: isomorphism invariance of
  `Group.IsIYBGroup`.
- `LeftBrace.isIYBGroup`: every finite left brace $(B, +, \cdot)$ has multiplicative group in
  `Group.IsIYBGroup` (via the left brace $M \times B$ with $M = (B \to \mathbb{Z}/2\mathbb{Z})$).
- `LeftBrace.isIYBGroup_trivialLeftBrace_zmod2`, `LeftBrace.isIYBGroup_zmod4LeftBrace`,
  `Group.not_isIYBGroup_of_infinite`: concrete positive and negative witnesses.
-/

public section

namespace YangBaxter.InvolutiveNondegenerateYBESolution

variable {X : Type*} (r : InvolutiveNondegenerateYBESolution X)

/-- The permutation group $\mathcal{G}(X, r) = \langle \lambda_x \mid x \in X \rangle \le
\mathrm{Sym}(X)$ of an involutive non-degenerate Yang--Baxter solution $(X, r)$. -/
@[expose] noncomputable def permGroup : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range r.leftPerm)

/-- Definitional equality for `YangBaxter.InvolutiveNondegenerateYBESolution.permGroup`. -/
theorem permGroup_def : r.permGroup = Subgroup.closure (Set.range r.leftPerm) := rfl

/-- Every left component permutation $\lambda_x$ belongs to $\mathcal{G}(X, r)$. -/
theorem leftPerm_mem_permGroup (x : X) : r.leftPerm x ∈ r.permGroup :=
  Subgroup.subset_closure ⟨x, rfl⟩

/-- Since $\sigma_x = \lambda_x^{-1}$, $\mathcal{G}(X, r)$ equals the permutation group generated
by the inverse maps $\sigma_x$. -/
theorem permGroup_eq_cycleSet_permGroup :
    r.permGroup = Subgroup.closure (Set.range r.sigmaPerm) := by
  refine le_antisymm ?_ ?_
  · rw [permGroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [show r.leftPerm x = (r.sigmaPerm x)⁻¹ from rfl]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [sigmaPerm_def]
    exact Subgroup.inv_mem _ (r.leftPerm_mem_permGroup x)

/-- Transport an involutive non-degenerate Yang--Baxter solution along a bijection `e : X ≃ Y`. -/
@[expose] noncomputable def congr {Y : Type*} (e : X ≃ Y) :
    InvolutiveNondegenerateYBESolution Y where
  toFun p := (e (r (e.symm p.1, e.symm p.2)).1, e (r (e.symm p.1, e.symm p.2)).2)
  isYBESolution' := by
    rw [isYBESolution_iff_forall]
    intro x y z
    have h := (isYBESolution_iff_forall r).mp r.isYBESolution (e.symm x) (e.symm y) (e.symm z)
    have h1 : ∀ a b c : Y,
        map12 (fun p : Y × Y ↦
          (e (r (e.symm p.1, e.symm p.2)).1, e (r (e.symm p.1, e.symm p.2)).2)) (a, b, c) =
        (e (map12 r (e.symm a, e.symm b, e.symm c)).1,
         e (map12 r (e.symm a, e.symm b, e.symm c)).2.1, c) := fun _ _ _ ↦ rfl
    have h2 : ∀ a b c : Y,
        map23 (fun p : Y × Y ↦
          (e (r (e.symm p.1, e.symm p.2)).1, e (r (e.symm p.1, e.symm p.2)).2)) (a, b, c) =
        (a,
         e (map23 r (e.symm a, e.symm b, e.symm c)).2.1,
         e (map23 r (e.symm a, e.symm b, e.symm c)).2.2) := fun _ _ _ ↦ rfl
    simp only [h1, h2, map12_apply, map23_apply, Equiv.symm_apply_apply] at h ⊢
    have hf := congr_arg Prod.fst h
    have hs1 := congr_arg (fun t ↦ t.2.1) h
    have hs2 := congr_arg (fun t ↦ t.2.2) h
    exact Prod.ext (congr_arg e hf) (Prod.ext (congr_arg e hs1) (congr_arg e hs2))
  involutive' p := by
    ext <;> simp
  bijective_left' y := by
    have hfn : ybeLeft (fun p : Y × Y ↦
        (e (r (e.symm p.1, e.symm p.2)).1, e (r (e.symm p.1, e.symm p.2)).2)) y =
        e ∘ ybeLeft r (e.symm y) ∘ e.symm := rfl
    rw [hfn]
    exact e.bijective.comp ((r.bijective_left' (e.symm y)).comp e.symm.bijective)
  bijective_right' y := by
    have hfn : ybeRight (fun p : Y × Y ↦
        (e (r (e.symm p.1, e.symm p.2)).1, e (r (e.symm p.1, e.symm p.2)).2)) y =
        e ∘ ybeRight r (e.symm y) ∘ e.symm := rfl
    rw [hfn]
    exact e.bijective.comp ((r.bijective_right' (e.symm y)).comp e.symm.bijective)

/-- Conjugating permutations by `e : X ≃ Y` maps `r.permGroup` isomorphically onto
`(r.congr e).permGroup`. -/
noncomputable def permGroupCongr {Y : Type*} (e : X ≃ Y) :
    r.permGroup ≃* (r.congr e).permGroup := by
  let permMulEquiv : Equiv.Perm X ≃* Equiv.Perm Y :=
    { toEquiv := e.permCongr
      map_mul' := fun σ τ ↦ by
        ext y
        simp [Equiv.permCongr_apply] }
  have hleft : ∀ y : Y, (r.congr e).leftPerm y = permMulEquiv (r.leftPerm (e.symm y)) := by
    intro y
    ext z
    simp [permMulEquiv, leftPerm_apply, congr, Equiv.permCongr_apply]
  have hmap : r.permGroup.map permMulEquiv.toMonoidHom = (r.congr e).permGroup := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, permGroup_def, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      have hx : permMulEquiv (r.leftPerm x) = (r.congr e).leftPerm (e x) := by
        rw [hleft (e x), e.symm_apply_apply]
      rw [hx]
      exact (r.congr e).leftPerm_mem_permGroup (e x)
    · rw [permGroup_def, Subgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      rw [hleft y]
      exact ⟨r.leftPerm (e.symm y), r.leftPerm_mem_permGroup (e.symm y), rfl⟩
  exact (permMulEquiv.subgroupMap r.permGroup).trans (MulEquiv.subgroupCongr hmap)

end YangBaxter.InvolutiveNondegenerateYBESolution

namespace Group

/-- A group $G$ is an **involutive Yang--Baxter group** ($\mathrm{IYB}$-group) if $G$ is finite
and isomorphic to $\mathcal{G}(X, r)$ for some finite nonempty involutive non-degenerate
set-theoretic solution $(X, r)$ of the Yang--Baxter equation. -/
@[expose] def IsIYBGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X)
      (r : YangBaxter.InvolutiveNondegenerateYBESolution X), Nonempty (G ≃* r.permGroup)

/-- Definitional equality for `Group.IsIYBGroup`. -/
theorem isIYBGroup_def (G : Type*) [Group G] :
    IsIYBGroup G =
      (Finite G ∧
        ∃ (X : Type) (_ : Finite X) (_ : Nonempty X)
          (r : YangBaxter.InvolutiveNondegenerateYBESolution X),
            Nonempty (G ≃* r.permGroup)) :=
  rfl

/-- Unfolding characterization of `Group.IsIYBGroup`. -/
theorem isIYBGroup_iff (G : Type*) [Group G] :
    IsIYBGroup G ↔
      Finite G ∧
        ∃ (X : Type) (_ : Finite X) (_ : Nonempty X)
          (r : YangBaxter.InvolutiveNondegenerateYBESolution X),
            Nonempty (G ≃* r.permGroup) :=
  Iff.rfl

/-- Every $\mathrm{IYB}$-group is finite. -/
theorem IsIYBGroup.finite {G : Type*} [Group G] (hG : IsIYBGroup G) : Finite G := hG.1

/-- Transport of `Group.IsIYBGroup` along a group isomorphism. -/
theorem IsIYBGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsIYBGroup G) (e : G ≃* H) : IsIYBGroup H := by
  obtain ⟨_, X, hXfin, hXne, r, ⟨eG⟩⟩ := hG
  exact ⟨Finite.of_equiv G e.toEquiv, X, hXfin, hXne, r, ⟨e.symm.trans eG⟩⟩

/-- `Group.IsIYBGroup` is invariant under group isomorphisms. -/
theorem isIYBGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsIYBGroup G ↔ IsIYBGroup H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end Group

section CJRForward

private structure CJRBrace (B : Type*) where
  fn : B → ZMod 2
  val : B

namespace CJRBrace

variable {B : Type*}

@[ext]
private theorem ext {x y : CJRBrace B} (hfn : x.fn = y.fn) (hval : x.val = y.val) : x = y := by
  cases x; cases y; cases hfn; cases hval; rfl

private def smulFn [Group B] (b : B) (f : B → ZMod 2) : B → ZMod 2 :=
  fun x ↦ f (b⁻¹ * x)

private lemma smulFn_one [Group B] (f : B → ZMod 2) : smulFn (1 : B) f = f := by
  ext x; simp [smulFn]

private lemma smulFn_mul [Group B] (a b : B) (f : B → ZMod 2) :
    smulFn (a * b) f = smulFn a (smulFn b f) := by
  ext x; simp [smulFn, mul_assoc]

private lemma smulFn_add [Group B] (b : B) (f g : B → ZMod 2) :
    smulFn b (f + g) = smulFn b f + smulFn b g := rfl

private lemma smulFn_zero [Group B] (b : B) : smulFn b (0 : B → ZMod 2) = 0 := rfl

private instance instAddCommGroup [AddCommGroup B] : AddCommGroup (CJRBrace B) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fn + y.fn, x.val + y.val⟩
  neg x := ⟨-x.fn, -x.val⟩
  sub x y := ⟨x.fn - y.fn, x.val - y.val⟩
  nsmul n x := ⟨n • x.fn, n • x.val⟩
  zsmul n x := ⟨n • x.fn, n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

private instance instGroup [Group B] : Group (CJRBrace B) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.fn + smulFn x.val y.fn, x.val * y.val⟩
  inv x := ⟨-(smulFn x.val⁻¹ x.fn), x.val⁻¹⟩
  mul_assoc x y z := ext
    (by
      change (x.fn + smulFn x.val y.fn) + smulFn (x.val * y.val) z.fn =
        x.fn + smulFn x.val (y.fn + smulFn y.val z.fn)
      rw [smulFn_add, smulFn_mul, add_assoc])
    (mul_assoc _ _ _)
  one_mul x := ext
    (by
      change 0 + smulFn (1 : B) x.fn = x.fn
      rw [zero_add, smulFn_one])
    (one_mul _)
  mul_one x := ext
    (by
      change x.fn + smulFn x.val 0 = x.fn
      rw [smulFn_zero, add_zero])
    (mul_one _)
  inv_mul_cancel x := ext
    (by
      change -(smulFn x.val⁻¹ x.fn) + smulFn x.val⁻¹ x.fn = 0
      rw [neg_add_cancel])
    (inv_mul_cancel _)

private instance instLeftBrace [LeftBrace B] : LeftBrace (CJRBrace B) where
  mul_add_add_self x y z := by
    refine ext ?_ (LeftBrace.mul_add_add_self x.val y.val z.val)
    change (x.fn + smulFn x.val (y.fn + z.fn)) + x.fn =
      (x.fn + smulFn x.val y.fn) + (x.fn + smulFn x.val z.fn)
    rw [smulFn_add]
    abel

private instance instFinite [Finite B] : Finite (CJRBrace B) :=
  Finite.of_equiv ((B → ZMod 2) × B)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.fn, x.val), fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instNonempty [Nonempty B] : Nonempty (CJRBrace B) :=
  ⟨⟨0, Classical.arbitrary B⟩⟩

private lemma lambda_apply [LeftBrace B] (x y : CJRBrace B) :
    LeftBrace.lambda x y = ⟨smulFn x.val y.fn, LeftBrace.lambda x.val y.val⟩ := by
  refine ext ?_ rfl
  change -x.fn + (x.fn + smulFn x.val y.fn) = smulFn x.val y.fn
  rw [neg_add_cancel_left]

end CJRBrace

/-- **Cedó--Jespers--del Río (forward direction)**: the multiplicative group of any finite left
brace $(B, +, \cdot)$ is an $\mathrm{IYB}$-group. -/
theorem LeftBrace.isIYBGroup {B : Type*} [LeftBrace B] [Finite B] : Group.IsIYBGroup B := by
  let r := LeftBrace.toInvolutiveNondegenerateYBESolution (CJRBrace B)
  let φ : B →* Equiv.Perm (CJRBrace B) :=
    { toFun := fun b ↦ r.leftPerm ⟨0, b⟩
      map_one' := by
        ext ⟨f, c⟩
        · simp only [r, YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
            LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply,
            CJRBrace.smulFn_one, Equiv.Perm.coe_one, id_eq]
        · simp only [r, YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
            LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply,
            map_one, Equiv.Perm.coe_one, id_eq]
          rfl
      map_mul' := fun a b ↦ by
        ext ⟨f, c⟩
        · simp only [r, YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
            LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply,
            CJRBrace.smulFn_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        · simp only [r, YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
            LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply,
            LeftBrace.lambda_mul_apply, Equiv.Perm.coe_mul, Function.comp_apply] }
  have hφ_fn : ∀ (b : B) (f : B → ZMod 2) (c : B),
      (φ b ⟨f, c⟩).fn = CJRBrace.smulFn b f := fun b f c ↦ by
    change (r.leftPerm ⟨0, b⟩ ⟨f, c⟩).fn = CJRBrace.smulFn b f
    rw [YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
      LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply]
  have hφ_val : ∀ (b : B) (f : B → ZMod 2) (c : B),
      (φ b ⟨f, c⟩).val = LeftBrace.lambda b c := fun b f c ↦ by
    change (r.leftPerm ⟨0, b⟩ ⟨f, c⟩).val = LeftBrace.lambda b c
    rw [YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
      LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply]
  have hφ_inj : Function.Injective φ := by
    classical
    intro a b hab
    let e₁ : B → ZMod 2 := fun x ↦ if x = (1 : B) then 1 else 0
    have hval := congrArg (fun σ : Equiv.Perm (CJRBrace B) ↦ (σ ⟨e₁, (1 : B)⟩).fn a) hab
    rw [hφ_fn, hφ_fn] at hval
    have h1 : CJRBrace.smulFn a e₁ a = (1 : ZMod 2) := by
      dsimp only [CJRBrace.smulFn, e₁]
      simp only [inv_mul_cancel, ↓reduceIte]
    rw [h1] at hval
    by_cases hba : b⁻¹ * a = 1
    · exact (eq_of_inv_mul_eq_one hba).symm
    · have h0 : CJRBrace.smulFn b e₁ a = (0 : ZMod 2) := by
        dsimp only [CJRBrace.smulFn, e₁]
        simp only [hba, ↓reduceIte]
      rw [h0] at hval
      exact absurd hval (by decide)
  have hrange : φ.range = r.permGroup := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact r.leftPerm_mem_permGroup ⟨0, b⟩
    · rw [YangBaxter.InvolutiveNondegenerateYBESolution.permGroup_def, Subgroup.closure_le]
      rintro _ ⟨⟨f, b⟩, rfl⟩
      refine ⟨b, ?_⟩
      ext ⟨g, c⟩
      · rw [hφ_fn]
        have hEq : (r.leftPerm ⟨f, b⟩ ⟨g, c⟩).fn = CJRBrace.smulFn b g := by
          rw [YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
            LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply]
        exact (congrFun hEq _).symm
      · rw [hφ_val]
        change LeftBrace.lambda b c = (r.leftPerm ⟨f, b⟩ ⟨g, c⟩).val
        rw [YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_apply,
          LeftBrace.toInvolutiveNondegenerateYBESolution_apply, CJRBrace.lambda_apply]
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (CJRBrace B)
  have hne : Nonempty (Fin n) := ⟨eFin ⟨0, 1⟩⟩
  refine ⟨‹Finite B›, Fin n, inferInstance, hne, r.congr eFin, ?_⟩
  exact ⟨(φ.ofInjective hφ_inj).trans
    ((MulEquiv.subgroupCongr hrange).trans (r.permGroupCongr eFin))⟩

end CJRForward

section Witnesses

/-- The trivial left brace on $\mathbb{Z}/2\mathbb{Z}$ has multiplicative group in
`Group.IsIYBGroup`. -/
theorem LeftBrace.isIYBGroup_trivialLeftBrace_zmod2 :
    Group.IsIYBGroup (TrivialLeftBrace (ZMod 2)) :=
  LeftBrace.isIYBGroup

/-- The nontrivial order-$4$ left brace `ZMod4LeftBrace` has multiplicative group in
`Group.IsIYBGroup`. -/
theorem LeftBrace.isIYBGroup_zmod4LeftBrace :
    Group.IsIYBGroup ZMod4LeftBrace :=
  LeftBrace.isIYBGroup

/-- No infinite group is an $\mathrm{IYB}$-group. -/
theorem Group.not_isIYBGroup_of_infinite (G : Type*) [Group G] [Infinite G] :
    ¬ Group.IsIYBGroup G := fun h ↦
  @not_finite G ‹Infinite G› h.finite

end Witnesses

