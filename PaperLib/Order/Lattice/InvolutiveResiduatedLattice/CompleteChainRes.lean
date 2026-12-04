module

public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Basic
public import PaperLib.Order.Lattice.ResiduatedCongruence
public import Mathlib.Order.Hom.CompleteLattice

/-!
# The Involutive Residuated Lattice $\mathbf{Res}(\mathbf{C})$ of a Complete Chain

This module constructs and analyzes the algebra $\mathbf{Res}(\mathbf{C})$ (`ResChain C`) of
all arbitrary-join-preserving (residuated) self-maps on an arbitrary complete chain `C`
(`[CompleteLinearOrder C]`):

1. **Carrier and lattice structure (`ResChain C`)**:
   - `ResChain C` wraps `sSupHom C C` with `FunLike`, `sSupHomClass`, `@[ext]`, and
     `ResChain.equivSupHom : ResChain C ≃ sSupHom C C`.
   - Pointwise `≤`, pointwise `⊔`, pointwise `⊓` (which preserves arbitrary joins on a complete
     linear order), pointwise `sSup`, `⊥` (`fun _ ↦ ⊥`), `⊤` (`fun x ↦ if x = ⊥ then ⊥ else ⊤`),
     and `sInf S := sSup {g | ∀ f ∈ S, g ≤ f}` give `CompleteLattice (ResChain C)` and
     `DistribLattice (ResChain C)`.
   - Composition `f * g := f.comp g` and identity `1 := id` give `Monoid (ResChain C)`.
2. **Predecessor `pred`, involution `invOp`, and full distributivity**:
   - `ResChain.pred C` sends $x \mapsto \bigvee \{y \in C \mid y < x\}$.
   - `ResChain.invOp f` sends $x \mapsto \bigvee \{y \in C \mid f(y) < x\}$ and satisfies
     $f \circ g \le \mathrm{pred} \iff g \le \mathrm{invOp}\;f$,
     $g \le \mathrm{invOp}\;f \iff f \le \mathrm{invOp}\;g$,
     $\mathrm{invOp}(\mathrm{invOp}\;f) = f$, antitonicity, and $\mathrm{invOp}\;1 = \mathrm{pred}$.
   - `FullyDistribInvolutiveResiduatedLattice (ResChain C)` holds with explicit `sSup` formulas
     `ResChain.ldiv_eq_sSup` and `ResChain.rdiv_eq_sSup` for the residuals.
3. **Uniqueness of the cyclic dualizing element**:
   - `ResChain.isCyclic_pred` and `ResChain.isDualizing_pred` establish that `pred C` is cyclic
     and dualizing.
   - `ResChain.eq_pred_of_isCyclic_isDualizing` proves that `pred C` is the unique cyclic
     dualizing element of `ResChain C`.
4. **Simplicity of $\mathbf{Res}(\mathbf{C})$**:
   - `ResChain.isSimple` and `ResChain.eq_bot_or_eq_top_of_isRLCongruence` prove that
     `ResChain C` is simple as a residuated lattice: every
     `θ : ResiduatedLattice.RLCon (ResChain C)` equals `⊥` or `⊤`.

## Main declarations

- `ResChain`, `ResChain.equivSupHom`, `ResChain.instCompleteLattice`,
  `ResChain.instDistribLattice`, `ResChain.instMonoid`: complete distributive lattice and monoid
  of join-preserving self-maps of a complete chain.
- `ResChain.pred`, `ResChain.invOp`, `ResChain.stepMap`,
  `ResChain.mul_le_pred_iff_le_invOp`, `ResChain.le_invOp_iff`, `ResChain.invOp_invOp`,
  `ResChain.invOp_antitone`, `ResChain.invOp_one`: predecessor map, step maps, and involution.
- `ResChain.instFullyDistribInvolutiveResiduatedLattice`, `ResChain.ldiv_eq_sSup`,
  `ResChain.rdiv_eq_sSup`: fully distributive involutive residuated lattice structure and supremum
  characterizations of the residuals.
- `ResChain.isCyclic_pred`, `ResChain.isDualizing_pred`,
  `ResChain.eq_pred_of_isCyclic_isDualizing`: uniqueness of the cyclic dualizing element.
- `ResChain.isSimple`, `ResChain.eq_bot_or_eq_top_of_isRLCongruence`: simplicity of
  $\mathbf{Res}(\mathbf{C})$.
-/

public section

namespace PaperLib

section ResChainCarrier

/-- The algebra $\mathbf{Res}(\mathbf{C})$ of all arbitrary-join-preserving self-maps on a
complete chain `C`. -/
structure ResChain (C : Type*) [CompleteLinearOrder C] where
  /-- The underlying `sSupHom C C`. -/
  toSupHom : sSupHom C C

namespace ResChain

variable {C : Type*} [CompleteLinearOrder C]

/-- `FunLike` instance identifying an element of `ResChain C` with its underlying function
$C \to C$. -/
instance instFunLike : FunLike (ResChain C) C C where
  coe f := f.toSupHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Every element of `ResChain C` preserves arbitrary suprema. -/
instance instsSupHomClass : sSupHomClass (ResChain C) C C where
  map_sSup f := f.toSupHom.map_sSup'

/-- Two elements of `ResChain C` are equal iff they agree pointwise on `C`. -/
@[ext]
lemma ext {f g : ResChain C} (h : ∀ x : C, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `ResChain.mk` agrees with its underlying `sSupHom`. -/
@[simp, grind =]
lemma coe_mk (f : sSupHom C C) (x : C) : (ResChain.mk f) x = f x := rfl

/-- Evaluation of `f.toSupHom` coincides with `f`. -/
@[simp, grind =]
lemma toSupHom_apply (f : ResChain C) (x : C) : f.toSupHom x = f x := rfl

/-- Canonical equivalence between `ResChain C` and `sSupHom C C`. -/
@[expose]
def equivSupHom : ResChain C ≃ sSupHom C C where
  toFun := toSupHom
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `ResChain.equivSupHom`. -/
@[simp, grind =]
lemma equivSupHom_apply (f : ResChain C) : equivSupHom f = f.toSupHom := rfl

/-- Inverse evaluation of `ResChain.equivSupHom`. -/
@[simp, grind =]
lemma equivSupHom_symm_apply (f : sSupHom C C) : equivSupHom.symm f = mk f := rfl

/-- Every element of `ResChain C` is monotone. -/
lemma monotone (f : ResChain C) : Monotone f :=
  OrderHomClass.monotone f

/-- Every element of `ResChain C` maps `⊥` to `⊥`. -/
lemma map_bot' (f : ResChain C) : f ⊥ = ⊥ :=
  map_bot f

/-- Binary meet of two join-preserving maps on a complete linear order preserves arbitrary
suprema. -/
lemma inf_map_sSup (f g : ResChain C) (s : Set C) :
    f (sSup s) ⊓ g (sSup s) = sSup ((fun x ↦ f x ⊓ g x) '' s) := by
  apply le_antisymm
  · rw [map_sSup, map_sSup]
    by_contra h
    have hlt : sSup ((fun x ↦ f x ⊓ g x) '' s) < sSup (f '' s) ⊓ sSup (g '' s) :=
      lt_of_not_ge h
    have hltf : sSup ((fun x ↦ f x ⊓ g x) '' s) < sSup (f '' s) :=
      lt_of_lt_of_le hlt inf_le_left
    have hltg : sSup ((fun x ↦ f x ⊓ g x) '' s) < sSup (g '' s) :=
      lt_of_lt_of_le hlt inf_le_right
    rcases lt_sSup_iff.mp hltf with ⟨_, ⟨x, hx, rfl⟩, hfx⟩
    rcases lt_sSup_iff.mp hltg with ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    rcases le_total x y with hxy | hyx
    · have hfy : sSup ((fun z ↦ f z ⊓ g z) '' s) < f y := lt_of_lt_of_le hfx (f.monotone hxy)
      have hmin : sSup ((fun z ↦ f z ⊓ g z) '' s) < f y ⊓ g y := lt_min hfy hgy
      exact not_le_of_gt hmin (le_sSup ⟨y, hy, rfl⟩)
    · have hgx : sSup ((fun z ↦ f z ⊓ g z) '' s) < g x := lt_of_lt_of_le hgy (g.monotone hyx)
      have hmin : sSup ((fun z ↦ f z ⊓ g z) '' s) < f x ⊓ g x := lt_min hfx hgx
      exact not_le_of_gt hmin (le_sSup ⟨x, hx, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact inf_le_inf (f.monotone (le_sSup hx)) (g.monotone (le_sSup hx))

/-- Pointwise supremum of a set of join-preserving maps preserves arbitrary suprema. -/
lemma sSup_map_sSup (S : Set (ResChain C)) (s : Set C) :
    sSup ((fun f : ResChain C ↦ f (sSup s)) '' S) =
      sSup ((fun x ↦ sSup ((fun f : ResChain C ↦ f x) '' S)) '' s) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    change f (sSup s) ≤ _
    rw [map_sSup]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : f x ≤ sSup ((fun g : ResChain C ↦ g x) '' S) :=
      le_sSup ⟨f, hf, rfl⟩
    exact le_trans h1 (le_sSup ⟨x, hx, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact le_trans (f.monotone (le_sSup hx)) (le_sSup ⟨f, hf, rfl⟩)

/-- Complete lattice structure on `ResChain C` with pointwise `≤`, `⊔`, `⊓`, and `sSup`. -/
instance instCompleteLattice : CompleteLattice (ResChain C) where
  le f g := ∀ x : C, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := le_trans (h₁ x) (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)
  sup f g := ⟨⟨fun x ↦ f x ⊔ g x, fun s ↦ by
    apply le_antisymm
    · rw [map_sSup, map_sSup]
      refine sup_le (sSup_le ?_) (sSup_le ?_)
      · rintro _ ⟨x, hx, rfl⟩
        exact le_trans le_sup_left (le_sSup ⟨x, hx, rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩
        exact le_trans le_sup_right (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact sup_le_sup (f.monotone (le_sSup hx)) (g.monotone (le_sSup hx))⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g := ⟨⟨fun x ↦ f x ⊓ g x, inf_map_sSup f g⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  sSup S := ⟨⟨fun x ↦ sSup ((fun f : ResChain C ↦ f x) '' S), sSup_map_sSup S⟩⟩
  isLUB_sSup S :=
    ⟨fun f hf x ↦ le_sSup ⟨f, hf, rfl⟩,
     fun g hg x ↦ sSup_le fun _ ⟨f, hf, hfx⟩ ↦ hfx ▸ hg hf x⟩
  sInf S := ⟨⟨fun x ↦ sSup ((fun f : ResChain C ↦ f x) ''
      {g : ResChain C | ∀ f ∈ S, ∀ y : C, g y ≤ f y}),
    sSup_map_sSup {g : ResChain C | ∀ f ∈ S, ∀ y : C, g y ≤ f y}⟩⟩
  isGLB_sInf S :=
    ⟨fun f hf x ↦ sSup_le fun _ ⟨g, hg, hgx⟩ ↦ hgx ▸ hg f hf x,
     fun g hg x ↦ le_sSup ⟨g, fun f hf y ↦ hg hf y, rfl⟩⟩
  top := ⟨⟨fun x ↦ by classical exact if x = ⊥ then ⊥ else ⊤, fun s ↦ by
    classical
    by_cases hs : sSup s = ⊥
    · simp only [hs, ↓reduceIte]
      symm
      rw [sSup_eq_bot]
      rintro _ ⟨x, hx, rfl⟩
      have hxb : x = ⊥ := le_bot_iff.mp (hs ▸ le_sSup hx)
      simp [hxb]
    · simp only [hs, ↓reduceIte]
      apply le_antisymm _ le_top
      have hne : ∃ x ∈ s, x ≠ ⊥ := by
        by_contra h
        push Not at h
        exact hs (le_bot_iff.mp (sSup_le fun x hx ↦ le_of_eq (h x hx)))
      rcases hne with ⟨x, hx, hxb⟩
      have hmem : (⊤ : C) ∈ (fun y ↦ if y = ⊥ then (⊥ : C) else ⊤) '' s :=
        ⟨x, hx, by simp [hxb]⟩
      exact le_sSup hmem⟩⟩
  le_top f x := by
    classical
    change f x ≤ if x = ⊥ then ⊥ else ⊤
    split_ifs with hx
    · rw [hx, map_bot]
    · exact le_top
  bot := ⟨⟨fun _ ↦ ⊥, fun s ↦ by
    apply le_antisymm bot_le
    refine sSup_le ?_
    rintro _ ⟨_, _, rfl⟩
    exact le_rfl⟩⟩
  bot_le _ _ := bot_le

/-- Pointwise order characterization on `ResChain C`. -/
lemma le_def {f g : ResChain C} : f ≤ g ↔ ∀ x : C, f x ≤ g x := Iff.rfl

/-- Pointwise evaluation of binary join in `ResChain C`. -/
@[simp, grind =]
lemma sup_apply (f g : ResChain C) (x : C) : (f ⊔ g) x = f x ⊔ g x := rfl

/-- Pointwise evaluation of binary meet in `ResChain C`. -/
@[simp, grind =]
lemma inf_apply (f g : ResChain C) (x : C) : (f ⊓ g) x = f x ⊓ g x := rfl

/-- Pointwise evaluation of arbitrary supremum in `ResChain C`. -/
@[simp, grind =]
lemma sSup_apply (S : Set (ResChain C)) (x : C) :
    (sSup S) x = sSup ((fun f : ResChain C ↦ f x) '' S) := rfl

/-- Pointwise evaluation of `⊥` in `ResChain C`. -/
@[simp, grind =]
lemma bot_apply (x : C) : (⊥ : ResChain C) x = ⊥ := rfl

/-- Pointwise evaluation of `⊤` in `ResChain C`. -/
@[simp, grind =]
lemma top_apply (x : C) : (⊤ : ResChain C) x = by classical exact if x = ⊥ then ⊥ else ⊤ := rfl

/-- `ResChain C` is a distributive lattice (pointwise from the linear order on `C`). -/
instance instDistribLattice : DistribLattice (ResChain C) where
  le_sup_inf f g h x := by
    simp only [sup_apply, inf_apply]
    exact le_sup_inf

/-- Monoid structure on `ResChain C` given by function composition and identity. -/
instance instMonoid : Monoid (ResChain C) where
  mul f g := ⟨f.toSupHom.comp g.toSupHom⟩
  one := ⟨sSupHom.id C⟩
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl

/-- Pointwise evaluation of multiplication (composition) in `ResChain C`. -/
@[simp, grind =]
lemma mul_apply (f g : ResChain C) (x : C) : (f * g) x = f (g x) := rfl

/-- Pointwise evaluation of `1` (identity) in `ResChain C`. -/
@[simp, grind =]
lemma one_apply (x : C) : (1 : ResChain C) x = x := rfl

end ResChain

end ResChainCarrier

section StepPredAndInvolution

namespace ResChain

variable {C : Type*} [CompleteLinearOrder C]

/-- The join-preserving step map $s_{a,b} \in \mathbf{Res}(\mathbf{C})$ sending $x \le a$ to
$\bot$ and $x > a$ to $b$. -/
@[expose]
def stepMap (a b : C) : ResChain C :=
  ⟨⟨fun x ↦ by classical exact if x ≤ a then ⊥ else b, fun s ↦ by
    classical
    by_cases h : sSup s ≤ a
    · simp only [h, ↓reduceIte]
      symm
      rw [sSup_eq_bot]
      rintro _ ⟨x, hx, rfl⟩
      simp [le_trans (le_sSup hx) h]
    · simp only [h, ↓reduceIte]
      apply le_antisymm
      · have hlt : a < sSup s := lt_of_not_ge h
        rcases lt_sSup_iff.mp hlt with ⟨x, hx, hax⟩
        have hmem : b ∈ (fun y ↦ if y ≤ a then ⊥ else b) '' s :=
          ⟨x, hx, by simp [not_le_of_gt hax]⟩
        exact le_sSup hmem
      · refine sSup_le ?_
        rintro _ ⟨x, _, rfl⟩
        change (if x ≤ a then ⊥ else b) ≤ b
        split_ifs
        · exact bot_le
        · exact le_rfl⟩⟩

/-- Pointwise evaluation of `ResChain.stepMap`. -/
@[simp, grind =]
lemma stepMap_apply (a b x : C) :
    stepMap a b x = by classical exact if x ≤ a then ⊥ else b := rfl

variable (C) in
/-- The predecessor map $\mathrm{pred} \in \mathbf{Res}(\mathbf{C})$ defined by
$\mathrm{pred}(x) = \bigvee \{y \in C \mid y < x\}$. -/
@[expose]
def pred : ResChain C :=
  ⟨⟨fun x ↦ sSup {y : C | y < x}, fun s ↦ by
    apply le_antisymm
    · refine sSup_le ?_
      intro y hy
      rcases lt_sSup_iff.mp hy with ⟨x, hx, hyx⟩
      exact le_trans (le_sSup hyx) (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      refine sSup_le ?_
      intro y hy
      exact le_sSup (lt_of_lt_of_le hy (le_sSup hx))⟩⟩

/-- Pointwise evaluation of `ResChain.pred`. -/
@[simp, grind =]
lemma pred_apply (x : C) : pred C x = sSup {y : C | y < x} := rfl

/-- For every $x \in C$, $\mathrm{pred}(x) \le x$. -/
lemma pred_le_self (x : C) : pred C x ≤ x :=
  sSup_le fun _ hy ↦ le_of_lt hy

/-- Strict inequality $y < x$ implies $y \le \mathrm{pred}(x)$. -/
lemma le_pred_of_lt {y x : C} (h : y < x) : y ≤ pred C x :=
  le_sSup h

/-- The involution $f' = \mathrm{invOp}\;f \in \mathbf{Res}(\mathbf{C})$ defined by
$f'(x) = \bigvee \{y \in C \mid f(y) < x\}$. -/
@[expose]
def invOp (f : ResChain C) : ResChain C :=
  ⟨⟨fun x ↦ sSup {y : C | f y < x}, fun s ↦ by
    apply le_antisymm
    · refine sSup_le ?_
      intro y hy
      rcases lt_sSup_iff.mp hy with ⟨x, hx, hfx⟩
      exact le_trans (le_sSup hfx) (le_sSup ⟨x, hx, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      refine sSup_le ?_
      intro y hy
      exact le_sSup (lt_of_lt_of_le hy (le_sSup hx))⟩⟩

/-- Pointwise evaluation of `ResChain.invOp`. -/
@[simp, grind =]
lemma invOp_apply (f : ResChain C) (x : C) : invOp f x = sSup {y : C | f y < x} := rfl

/-- Key Galois characterization of `invOp` via `pred`:
$f \circ g \le \mathrm{pred} \iff g \le \mathrm{invOp}\;f$. -/
theorem mul_le_pred_iff_le_invOp (f g : ResChain C) :
    f * g ≤ pred C ↔ g ≤ invOp f := by
  constructor
  · intro h x
    change g x ≤ sSup {y : C | f y < x}
    by_contra hlt
    have hgt : sSup {y : C | f y < x} < g x := lt_of_not_ge hlt
    have hfx : x ≤ f (g x) := by
      by_contra hlt'
      exact not_le_of_gt hgt (le_sSup (lt_of_not_ge hlt'))
    have hpred : f (g x) ≤ pred C x := h x
    have hxp : x ≤ pred C x := le_trans hfx hpred
    have hx_eq : x = sSup {z : C | z < x} := le_antisymm hxp (pred_le_self x)
    have hgx_sup : g x = sSup (g '' {z : C | z < x}) := by
      conv_lhs => rw [hx_eq]
      exact map_sSup g {z : C | z < x}
    rw [hgx_sup] at hgt
    rcases lt_sSup_iff.mp hgt with ⟨_, ⟨z, hzx, rfl⟩, hgz⟩
    have hfz_lt : f (g z) < x :=
      lt_of_le_of_lt (le_trans (h z) (pred_le_self z)) hzx
    exact not_le_of_gt hgz (le_sSup hfz_lt)
  · intro h x
    change f (g x) ≤ sSup {y : C | y < x}
    have hfg : f (g x) ≤ f (invOp f x) := f.monotone (h x)
    refine le_trans hfg ?_
    rw [invOp_apply, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_sSup hy

/-- Symmetry of the `invOp` inequality: $g \le \mathrm{invOp}\;f \iff f \le \mathrm{invOp}\;g$. -/
theorem le_invOp_iff (f g : ResChain C) : g ≤ invOp f ↔ f ≤ invOp g := by
  have hdir : ∀ a b : ResChain C, b ≤ invOp a → a ≤ invOp b := by
    intro a b hab x
    change a x ≤ sSup {y : C | b y < x}
    by_contra hlt
    have hgt : sSup {y : C | b y < x} < a x := lt_of_not_ge hlt
    have hxa : x ≤ b (a x) := by
      by_contra hlt'
      exact not_le_of_gt hgt (le_sSup (lt_of_not_ge hlt'))
    by_cases hxs : sSup {z : C | z < x} < x
    · have hba : b (a x) ≤ invOp a (a x) := hab (a x)
      have hia : invOp a (a x) ≤ pred C x := by
        rw [invOp_apply, pred_apply]
        refine sSup_le ?_
        intro z hz
        have hzx : z < x := by
          by_contra hxz
          exact not_le_of_gt hz (a.monotone (le_of_not_gt hxz))
        exact le_sSup hzx
      exact not_le_of_gt hxs (le_trans hxa (le_trans hba hia))
    · have hx_eq : x = sSup {z : C | z < x} := le_antisymm (le_of_not_gt hxs) (pred_le_self x)
      have hax_sup : a x = sSup (a '' {z : C | z < x}) := by
        conv_lhs => rw [hx_eq]
        exact map_sSup a {z : C | z < x}
      rw [hax_sup] at hgt
      rcases lt_sSup_iff.mp hgt with ⟨_, ⟨z, hzx, rfl⟩, haz⟩
      have hba : b (a z) ≤ invOp a (a z) := hab (a z)
      have hia : invOp a (a z) ≤ z := by
        rw [invOp_apply]
        refine sSup_le ?_
        intro w hw
        by_contra hzw
        exact not_le_of_gt hw (a.monotone (le_of_lt (lt_of_not_ge hzw)))
      have hbz_lt : b (a z) < x := lt_of_le_of_lt (le_trans hba hia) hzx
      exact not_le_of_gt haz (le_sSup hbz_lt)
  exact ⟨hdir f g, hdir g f⟩

/-- `invOp` is an involution: $\mathrm{invOp}(\mathrm{invOp}\;f) = f$. -/
@[simp, grind =]
theorem invOp_invOp (f : ResChain C) : invOp (invOp f) = f := by
  apply le_antisymm
  · intro x
    rw [invOp_apply]
    refine sSup_le ?_
    intro y hy
    by_contra hfy
    have hlt : f x < y := lt_of_not_ge hfy
    have hle : x ≤ invOp f y := le_sSup hlt
    exact not_le_of_gt hy hle
  · exact (le_invOp_iff f (invOp f)).mp le_rfl

/-- `invOp` is antitone. -/
theorem invOp_antitone : Antitone (invOp (C := C)) := by
  intro f g hfg x
  rw [invOp_apply, invOp_apply]
  refine sSup_le ?_
  intro y hy
  exact le_sSup (lt_of_le_of_lt (hfg y) hy)

/-- `invOp` maps the identity `1` to `pred C`. -/
@[simp, grind =]
theorem invOp_one : invOp (1 : ResChain C) = pred C := by
  ext x
  simp only [invOp_apply, one_apply, pred_apply]

/-- Left involutive residuation law in `ResChain C`. -/
lemma mul_le_iff_le_invOp_mul (f g h : ResChain C) :
    f * g ≤ h ↔ g ≤ invOp (invOp h * f) := by
  rw [← mul_le_pred_iff_le_invOp, mul_assoc]
  constructor
  · intro hle
    have hmono : invOp h * (f * g) ≤ invOp h * h := fun x ↦ (invOp h).monotone (hle x)
    exact le_trans hmono
      ((mul_le_pred_iff_le_invOp (invOp h) h).mpr (by rw [invOp_invOp]))
  · intro hle
    have h1 : f * g ≤ invOp (invOp h) :=
      (mul_le_pred_iff_le_invOp (invOp h) (f * g)).mp hle
    rwa [invOp_invOp] at h1

/-- Right involutive residuation law in `ResChain C`. -/
lemma mul_le_iff_le_mul_invOp (f g h : ResChain C) :
    f * g ≤ h ↔ f ≤ invOp (g * invOp h) := by
  have hstep : f * g ≤ h ↔ invOp h * f ≤ invOp g := by
    rw [mul_le_iff_le_invOp_mul, le_invOp_iff]
  rw [hstep]
  calc
    invOp h * f ≤ invOp g ↔ f ≤ invOp (invOp (invOp g) * invOp h) :=
      mul_le_iff_le_invOp_mul (invOp h) f (invOp g)
    _ ↔ f ≤ invOp (g * invOp h) := by rw [invOp_invOp]

/-- `ResChain C` is a fully distributive involutive residuated lattice. -/
instance instFullyDistribInvolutiveResiduatedLattice :
    FullyDistribInvolutiveResiduatedLattice (ResChain C) where
  inv := invOp
  inv_antitone _ _ h := invOp_antitone h
  inv_inv := invOp_invOp
  mul_le_iff_le_inv_mul := mul_le_iff_le_invOp_mul
  mul_le_iff_le_mul_inv := mul_le_iff_le_mul_invOp
  mul_inf f g h := ext fun x ↦ by
    simp only [mul_apply, inf_apply]
    rcases le_total (g x) (h x) with hgh | hhg
    · rw [inf_eq_left.mpr hgh, inf_eq_left.mpr (f.monotone hgh)]
    · rw [inf_eq_right.mpr hhg, inf_eq_right.mpr (f.monotone hhg)]
  inf_mul _ _ _ := ext fun _ ↦ rfl

/-- The involution of `ResChain C` coincides with `ResChain.invOp`. -/
@[simp, grind =]
lemma inv_eq_invOp (f : ResChain C) : InvolutionLattice.inv f = invOp f := rfl

/-- Supremum characterization of left division in `ResChain C`:
$f \backslash g = \bigvee \{h \in \mathbf{Res}(\mathbf{C}) \mid f \cdot h \le g\}$. -/
theorem ldiv_eq_sSup (f g : ResChain C) :
    ldiv f g = sSup {h : ResChain C | f * h ≤ g} := by
  apply le_antisymm
  · exact le_sSup (show ldiv f g ∈ {h : ResChain C | f * h ≤ g} from
      ResiduatedLattice.mul_ldiv_le f g)
  · refine sSup_le ?_
    intro h hh
    exact ResiduatedLattice.le_ldiv_iff.mpr hh

/-- Supremum characterization of right division in `ResChain C`:
$g / f = \bigvee \{h \in \mathbf{Res}(\mathbf{C}) \mid h \cdot f \le g\}$. -/
theorem rdiv_eq_sSup (g f : ResChain C) :
    rdiv g f = sSup {h : ResChain C | h * f ≤ g} := by
  apply le_antisymm
  · exact le_sSup (show rdiv g f ∈ {h : ResChain C | h * f ≤ g} from
      ResiduatedLattice.rdiv_mul_le f g)
  · refine sSup_le ?_
    intro h hh
    exact ResiduatedLattice.le_rdiv_iff.mpr hh

end ResChain

end StepPredAndInvolution

section UniquenessOfCyclicDualizing

namespace ResChain

variable {C : Type*} [CompleteLinearOrder C]

/-- `pred C` is a cyclic element of `ResChain C`. -/
theorem isCyclic_pred : ResiduatedLattice.IsCyclic (pred C) := by
  have h : InvolutionLattice.inv (1 : ResChain C) = pred C := invOp_one
  rw [← h]
  exact InvolutiveResiduatedLattice.isCyclic_inv_one

/-- `pred C` is a dualizing element of `ResChain C`. -/
theorem isDualizing_pred : ResiduatedLattice.IsDualizing (pred C) := by
  have h : InvolutionLattice.inv (1 : ResChain C) = pred C := invOp_one
  rw [← h]
  exact InvolutiveResiduatedLattice.isDualizing_inv_one

/-- In `ResChain C`, `pred C` is the unique cyclic dualizing element. -/
theorem eq_pred_of_isCyclic_isDualizing {q : ResChain C}
    (hcyc : ResiduatedLattice.IsCyclic q) (hdual : ResiduatedLattice.IsDualizing q) :
    q = pred C := by
  classical
  by_cases htriv : (⊥ : C) = ⊤
  · ext x
    have hbot : ∀ y : C, y = ⊥ := fun y ↦ le_bot_iff.mp (htriv.symm ▸ le_top)
    rw [hbot (q x), hbot (pred C x)]
  · have hbt : (⊥ : C) < ⊤ := lt_of_le_of_ne bot_le htriv
    have hq_ne_top : q ≠ ⊤ := by
      intro hq
      have hld_one : ldiv (1 : ResChain C) ⊤ = ⊤ :=
        eq_top_iff.mpr (ResiduatedLattice.le_ldiv_iff.mpr le_top)
      have hld_bot : ldiv (⊥ : ResChain C) ⊤ = ⊤ :=
        eq_top_iff.mpr (ResiduatedLattice.le_ldiv_iff.mpr le_top)
      have h1 : (1 : ResChain C) = rdiv ⊤ ⊤ := by
        have hd := hdual.rdiv_ldiv (1 : ResChain C)
        rw [hq, hld_one] at hd
        exact hd.symm
      have h0 : (⊥ : ResChain C) = rdiv ⊤ ⊤ := by
        have hd := hdual.rdiv_ldiv (⊥ : ResChain C)
        rw [hq, hld_bot] at hd
        exact hd.symm
      have heq : (1 : ResChain C) = ⊥ := h1.trans h0.symm
      have htop_eq : (1 : ResChain C) ⊤ = (⊥ : ResChain C) ⊤ := congrArg (fun f ↦ f ⊤) heq
      simp only [one_apply, bot_apply] at htop_eq
      exact htriv htop_eq.symm
    apply le_antisymm
    · -- First show `q ≤ pred C`
      have hm_le : ∀ c : C, sInf {z : C | ∃ y : C, c < y ∧ q y = z} ≤ c := by
        intro c
        let m : C := sInf {z : C | ∃ y : C, c < y ∧ q y = z}
        have hstep_le : stepMap (⊥ : C) m * stepMap c (⊤ : C) ≤ q := by
          intro y
          simp only [mul_apply, stepMap_apply]
          by_cases hyc : y ≤ c
          · simp [hyc]
          · have hcy : c < y := lt_of_not_ge hyc
            simp only [hyc, ↓reduceIte, not_le_of_gt hbt]
            exact sInf_le ⟨y, hcy, rfl⟩
        have hcyc_le : stepMap c (⊤ : C) * stepMap (⊥ : C) m ≤ q := by
          have h1 : stepMap (⊥ : C) m ≤ rdiv q (stepMap c (⊤ : C)) :=
            ResiduatedLattice.le_rdiv_iff.mpr hstep_le
          rw [hcyc] at h1
          exact ResiduatedLattice.le_ldiv_iff.mp h1
        by_contra hcm
        have hlt : c < m := lt_of_not_ge hcm
        have htop_le : (⊤ : ResChain C) ≤ q := by
          intro y
          have hy := hcyc_le y
          simp only [top_apply, mul_apply, stepMap_apply] at hy ⊢
          by_cases hyb : y = ⊥
          · simp [hyb]
          · have hnb : ¬ y ≤ ⊥ := fun h ↦ hyb (le_bot_iff.mp h)
            simp only [hyb, ↓reduceIte]
            simp only [hnb, ↓reduceIte, not_le_of_gt hlt] at hy
            exact hy
        exact hq_ne_top (eq_top_iff.mpr htop_le)
      intro x
      by_cases hpx : pred C x < x
      · have hle_m : q x ≤ sInf {z : C | ∃ y : C, pred C x < y ∧ q y = z} := by
          refine le_sInf ?_
          rintro z ⟨y, hpy, rfl⟩
          have hxy : x ≤ y := by
            by_contra hyx
            exact not_le_of_gt hpy (le_pred_of_lt (lt_of_not_ge hyx))
          exact q.monotone hxy
        exact le_trans hle_m (hm_le (pred C x))
      · have hx_eq : x = sSup {z : C | z < x} :=
          le_antisymm (le_of_not_gt hpx) (pred_le_self x)
        by_contra hlt
        have hgt : pred C x < q x := lt_of_not_ge hlt
        have hxlt : x < q x := lt_of_le_of_lt (le_of_not_gt hpx) hgt
        have hqx_sup : q x = sSup (q '' {z : C | z < x}) := by
          conv_lhs => rw [hx_eq]
          exact map_sSup q {z : C | z < x}
        rw [hqx_sup] at hxlt
        rcases lt_sSup_iff.mp hxlt with ⟨_, ⟨z, hzx, rfl⟩, hqz⟩
        have hle_m : q z ≤ sInf {w : C | ∃ y : C, z < y ∧ q y = w} := by
          refine le_sInf ?_
          rintro w ⟨y, hzy, rfl⟩
          exact q.monotone (le_of_lt hzy)
        have hzl : z < q z := lt_trans hzx hqz
        exact not_le_of_gt hzl (le_trans hle_m (hm_le z))
    · -- Second show `pred C ≤ q`
      intro x
      rw [pred_apply]
      refine sSup_le ?_
      intro c hcx
      have hbot : stepMap c (⊤ : C) * stepMap (⊥ : C) c ≤ q := by
        intro y
        simp only [mul_apply, stepMap_apply]
        by_cases hy : y ≤ ⊥
        · simp [hy]
        · simp [hy]
      have hcomm : stepMap (⊥ : C) c * stepMap c (⊤ : C) ≤ q := by
        have h1 : stepMap (⊥ : C) c ≤ ldiv (stepMap c (⊤ : C)) q :=
          ResiduatedLattice.le_ldiv_iff.mpr hbot
        rw [← hcyc] at h1
        exact ResiduatedLattice.le_rdiv_iff.mp h1
      have hx := hcomm x
      simp only [mul_apply, stepMap_apply, not_le_of_gt hcx, not_le_of_gt hbt, ↓reduceIte] at hx
      exact hx

end ResChain

end UniquenessOfCyclicDualizing

section Simplicity

namespace ResChain

variable {C : Type*} [CompleteLinearOrder C]

/-- Every residuated lattice congruence on `ResChain C` is either `⊥` or `⊤`:
$\mathbf{Res}(\mathbf{C})$ is simple. -/
theorem isSimple (θ : _root_.ResiduatedLattice.RLCon (ResChain C)) : θ = ⊥ ∨ θ = ⊤ := by
  classical
  by_cases hbot : θ = ⊥
  · exact Or.inl hbot
  · right
    have hex_ne : ∃ a b : ResChain C, (a, b) ∈ θ ∧ a ≠ b := by
      by_contra h
      push Not at h
      apply hbot
      apply le_antisymm _ bot_le
      rintro ⟨a, b⟩ hab
      have heq : a = b := h a b hab
      subst heq
      exact (⊥ : _root_.ResiduatedLattice.RLCon (ResChain C)).isLatticeCongruence.refl a
    rcases hex_ne with ⟨a, b, hab, hne⟩
    have hnotle : ¬ a ≤ b ∨ ¬ b ≤ a := by
      by_contra h
      push Not at h
      exact hne (le_antisymm h.1 h.2)
    have hex_lt_one : ∃ f : ResChain C, (f, 1) ∈ θ ∧ f < 1 := by
      rcases hnotle with hnab | hnba
      · refine ⟨ldiv a b ⊓ 1, ?_, ?_⟩
        · have hld : (ldiv a a, ldiv a b) ∈ θ :=
            θ.isRLCongruence.2.2.1 (θ.isLatticeCongruence.refl a) hab
          have hinf : (ldiv a a ⊓ 1, ldiv a b ⊓ 1) ∈ θ :=
            θ.isLatticeCongruence.inf_compat hld (θ.isLatticeCongruence.refl 1)
          rw [inf_eq_right.mpr (ResiduatedLattice.one_le_ldiv_self a)] at hinf
          exact θ.isLatticeCongruence.symm hinf
        · refine lt_of_le_of_ne inf_le_right fun heq ↦ hnab ?_
          have h1 : (1 : ResChain C) ≤ ldiv a b := by
            rw [← heq]
            exact inf_le_left
          exact ResiduatedLattice.one_le_ldiv_iff.mp h1
      · refine ⟨ldiv b a ⊓ 1, ?_, ?_⟩
        · have hld : (ldiv b b, ldiv b a) ∈ θ :=
            θ.isRLCongruence.2.2.1 (θ.isLatticeCongruence.refl b) (θ.isLatticeCongruence.symm hab)
          have hinf : (ldiv b b ⊓ 1, ldiv b a ⊓ 1) ∈ θ :=
            θ.isLatticeCongruence.inf_compat hld (θ.isLatticeCongruence.refl 1)
          rw [inf_eq_right.mpr (ResiduatedLattice.one_le_ldiv_self b)] at hinf
          exact θ.isLatticeCongruence.symm hinf
        · refine lt_of_le_of_ne inf_le_right fun heq ↦ hnba ?_
          have h1 : (1 : ResChain C) ≤ ldiv b a := by
            rw [← heq]
            exact inf_le_left
          exact ResiduatedLattice.one_le_ldiv_iff.mp h1
    rcases hex_lt_one with ⟨f, hf1, hflt⟩
    have hex_c : ∃ c : C, f c < c := by
      by_contra h
      push Not at h
      have h1f : (1 : ResChain C) ≤ f := fun x ↦ h x
      exact not_le_of_gt hflt h1f
    rcases hex_c with ⟨c, hfc⟩
    have hbot_top : ((⊥ : ResChain C), (⊤ : ResChain C)) ∈ θ := by
      have hmul1 : (stepMap (f c) (⊤ : C) * f * stepMap (⊥ : C) c,
          stepMap (f c) (⊤ : C) * 1 * stepMap (⊥ : C) c) ∈ θ :=
        θ.isRLCongruence.2.1
          (θ.isRLCongruence.2.1 (θ.isLatticeCongruence.refl _) hf1)
          (θ.isLatticeCongruence.refl _)
      have hlhs : stepMap (f c) (⊤ : C) * f * stepMap (⊥ : C) c = ⊥ := by
        ext x
        simp only [mul_apply, stepMap_apply, bot_apply]
        by_cases hx : x ≤ ⊥
        · simp [hx]
        · simp [hx]
      have hrhs : stepMap (f c) (⊤ : C) * 1 * stepMap (⊥ : C) c = ⊤ := by
        ext x
        simp only [mul_apply, one_apply, stepMap_apply, top_apply]
        by_cases hxb : x = ⊥
        · simp [hxb]
        · have hnb : ¬ x ≤ ⊥ := fun h ↦ hxb (le_bot_iff.mp h)
          simp only [hxb, hnb, not_le_of_gt hfc, ↓reduceIte]
      rwa [hlhs, hrhs] at hmul1
    apply eq_top_iff.mpr
    rintro ⟨x, y⟩ _
    have hx_bot : (x, (⊥ : ResChain C)) ∈ θ := by
      have h1 := θ.isLatticeCongruence.inf_compat (θ.isLatticeCongruence.refl x) hbot_top
      rw [inf_top_eq, inf_bot_eq] at h1
      exact θ.isLatticeCongruence.symm h1
    have hy_bot : (y, (⊥ : ResChain C)) ∈ θ := by
      have h1 := θ.isLatticeCongruence.inf_compat (θ.isLatticeCongruence.refl y) hbot_top
      rw [inf_top_eq, inf_bot_eq] at h1
      exact θ.isLatticeCongruence.symm h1
    exact θ.isLatticeCongruence.trans hx_bot (θ.isLatticeCongruence.symm hy_bot)

/-- Unbundled simplicity of `ResChain C`: every set of pairs satisfying
`ResiduatedLattice.IsRLCongruence` is either the diagonal (bottom) congruence or `Set.univ`. -/
theorem eq_bot_or_eq_top_of_isRLCongruence {θ : Set (ResChain C × ResChain C)}
    (hθ : _root_.ResiduatedLattice.IsRLCongruence θ) :
    θ = ((⊥ : _root_.ResiduatedLattice.RLCon (ResChain C)) : Set (ResChain C × ResChain C)) ∨
      θ = Set.univ := by
  rcases isSimple ⟨θ, hθ⟩ with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

end ResChain

end Simplicity

end PaperLib
