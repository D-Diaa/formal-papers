module

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import PaperLib.NumberTheory.Modular.FreeProduct

/-!
# Rolli's Free Product Quasimorphism Construction

Odd bounded functions on factor groups, Rolli's word-sum quasimorphism construction on arbitrary
indexed and binary free products `Monoid.CoprodI G` and `Monoid.Coprod G₀ G₁`, and the cyclically
reduced alternating-word conjugacy normal form in binary free products.

## Main declarations

- `Group.IsOddBounded`, `Group.isOddBounded_def`, `Group.isOddBounded_iff`,
  `Group.IsOddBounded.map_one`, `Group.IsOddBounded.isQuasimorphismWith`, `Group.zmod3Sign`,
  `Group.isOddBounded_zmod3Sign`, `Group.not_isOddBounded_const_one`.
- `Monoid.CoprodI.rolliQuasimorphism`, `Monoid.CoprodI.rolliQuasimorphism_def`,
  `Monoid.CoprodI.rolliQuasimorphism_word_prod`, `Monoid.CoprodI.rolliQuasimorphism_neWord_prod`,
  `Monoid.CoprodI.rolliQuasimorphism_one`, `Monoid.CoprodI.rolliQuasimorphism_of`,
  `Monoid.CoprodI.rolliQuasimorphism_inv`,
  `Monoid.CoprodI.isQuasimorphismWith_rolliQuasimorphism`,
  `Monoid.CoprodI.quasimorphismDefect_rolliQuasimorphism_le`.
- `Monoid.Coprod.rolliQuasimorphism`, `Monoid.Coprod.rolliQuasimorphism_def`,
  `Monoid.Coprod.rolliQuasimorphism_one`, `Monoid.Coprod.rolliQuasimorphism_inl`,
  `Monoid.Coprod.rolliQuasimorphism_inr`, `Monoid.Coprod.rolliQuasimorphism_inv`,
  `Monoid.Coprod.rolliQuasimorphism_alternating_prod`,
  `Monoid.Coprod.isQuasimorphismWith_rolliQuasimorphism`,
  `Monoid.Coprod.quasimorphismDefect_rolliQuasimorphism_le`,
  `Monoid.Coprod.exists_isConj_inl_or_inr_or_alternating_prod`.
-/

@[expose] public section

namespace Group

section OddBounded

variable {G H : Type*} [Group G] [Group H]

/-- A real-valued function `f : G → ℝ` is `C`-odd-bounded if `0 ≤ C`, `f g⁻¹ = -f g`, and
`|f g| ≤ C` for all `g : G`. -/
def IsOddBounded (C : ℝ) (f : G → ℝ) : Prop :=
  0 ≤ C ∧ (∀ g : G, f g⁻¹ = -f g) ∧ (∀ g : G, |f g| ≤ C)

/-- Definitional unfolding of `Group.IsOddBounded`. -/
theorem isOddBounded_def (C : ℝ) (f : G → ℝ) :
    IsOddBounded C f = (0 ≤ C ∧ (∀ g : G, f g⁻¹ = -f g) ∧ (∀ g : G, |f g| ≤ C)) := rfl

/-- Characterization of `Group.IsOddBounded C f`. -/
@[simp, grind =] theorem isOddBounded_iff {C : ℝ} {f : G → ℝ} :
    IsOddBounded C f ↔ 0 ≤ C ∧ (∀ g : G, f g⁻¹ = -f g) ∧ (∀ g : G, |f g| ≤ C) := Iff.rfl

/-- An odd-bounded function vanishes at the identity `1`. -/
theorem IsOddBounded.map_one {C : ℝ} {f : G → ℝ} (hf : IsOddBounded C f) : f 1 = 0 := by
  have h1 := hf.2.1 1
  rw [inv_one] at h1
  linarith

/-- Oddness projection `f g⁻¹ = -f g` of `Group.IsOddBounded`. -/
theorem IsOddBounded.map_inv {C : ℝ} {f : G → ℝ} (hf : IsOddBounded C f) (g : G) :
    f g⁻¹ = -f g := hf.2.1 g

/-- Uniform bound `|f g| ≤ C` of `Group.IsOddBounded`. -/
theorem IsOddBounded.abs_le {C : ℝ} {f : G → ℝ} (hf : IsOddBounded C f) (g : G) :
    |f g| ≤ C := hf.2.2 g

/-- Monotonicity of `Group.IsOddBounded` in the bound `C₁ ≤ C₂`. -/
theorem IsOddBounded.mono {C₁ C₂ : ℝ} {f : G → ℝ} (hf : IsOddBounded C₁ f) (hC : C₁ ≤ C₂) :
    IsOddBounded C₂ f := ⟨hf.1.trans hC, hf.2.1, fun g ↦ (hf.2.2 g).trans hC⟩

/-- Every `C`-odd-bounded function is a `(3 * C)`-quasimorphism. -/
theorem IsOddBounded.isQuasimorphismWith {C : ℝ} {f : G → ℝ} (hf : IsOddBounded C f) :
    IsQuasimorphismWith (3 * C) f := isQuasimorphismWith_of_bounded hf.1 hf.2.2

/-- Pullback of a `C`-odd-bounded function along a group homomorphism is `C`-odd-bounded. -/
theorem IsOddBounded.comp_monoidHom {C : ℝ} {f : G → ℝ} (hf : IsOddBounded C f) (α : H →* G) :
    IsOddBounded C (f ∘ α) :=
  ⟨hf.1, fun x ↦ by simp [Function.comp_apply, hf.map_inv], fun x ↦ hf.abs_le (α x)⟩

/-- The identically zero function is `0`-odd-bounded. -/
theorem isOddBounded_zero : IsOddBounded 0 (fun _ : G ↦ (0 : ℝ)) :=
  ⟨le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

end OddBounded

section OddBoundedWitnesses

/-- The canonical odd sign function on `Multiplicative (ZMod 3)`, sending `0 ↦ 0`, `1 ↦ 1`, and
`2 ↦ -1`. -/
def zmod3Sign (x : Multiplicative (ZMod 3)) : ℝ :=
  if (Multiplicative.toAdd x).val = 1 then 1
  else if (Multiplicative.toAdd x).val = 2 then -1
  else 0

/-- Definitional unfolding of `Group.zmod3Sign`. -/
theorem zmod3Sign_def (x : Multiplicative (ZMod 3)) :
    zmod3Sign x =
      if (Multiplicative.toAdd x).val = 1 then 1
      else if (Multiplicative.toAdd x).val = 2 then -1
      else 0 := rfl

/-- `zmod3Sign` vanishes at `1 = Multiplicative.ofAdd 0`. -/
@[simp, grind =] theorem zmod3Sign_one : zmod3Sign 1 = 0 := by
  simp [zmod3Sign]

/-- `zmod3Sign` sends `Multiplicative.ofAdd 1` to `1`. -/
@[simp, grind =] theorem zmod3Sign_ofAdd_one : zmod3Sign (Multiplicative.ofAdd (1 : ZMod 3)) = 1 :=
  rfl

/-- `zmod3Sign` sends `Multiplicative.ofAdd 2` to `-1`. -/
@[simp, grind =] theorem zmod3Sign_ofAdd_two :
    zmod3Sign (Multiplicative.ofAdd (2 : ZMod 3)) = -1 := rfl

private lemma zmod3_cases (x : Multiplicative (ZMod 3)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨ x = Multiplicative.ofAdd (2 : ZMod 3) := by
  have hlt : (Multiplicative.toAdd x).val < 3 := ZMod.val_lt _
  have hv : (Multiplicative.toAdd x).val = 0 ∨ (Multiplicative.toAdd x).val = 1 ∨
      (Multiplicative.toAdd x).val = 2 := by omega
  rcases hv with h0 | h1 | h2
  · left; exact Multiplicative.toAdd.injective (ZMod.val_eq_zero _ |>.mp h0)
  · right; left
    exact Multiplicative.toAdd.injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) h1)
  · right; right
    exact Multiplicative.toAdd.injective
      (by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) h2)

/-- `Group.zmod3Sign` is `1`-odd-bounded on `Multiplicative (ZMod 3)`. -/
theorem isOddBounded_zmod3Sign : IsOddBounded 1 zmod3Sign := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases zmod3_cases x with rfl | rfl | rfl
    · simp
    · change zmod3Sign (Multiplicative.ofAdd (-(1 : ZMod 3))) = -1
      rw [show -(1 : ZMod 3) = 2 from rfl]; simp
    · change zmod3Sign (Multiplicative.ofAdd (-(2 : ZMod 3))) = -(-1)
      rw [show -(2 : ZMod 3) = 1 from rfl]; simp
  · rcases zmod3_cases x with rfl | rfl | rfl <;> norm_num

/-- The constant function `1` on `Multiplicative (ZMod 3)` is not `C`-odd-bounded for any `C`. -/
theorem not_isOddBounded_const_one (C : ℝ) :
    ¬IsOddBounded C (fun _ : Multiplicative (ZMod 3) ↦ (1 : ℝ)) := fun h ↦ by
  have h0 := h.map_one
  norm_num at h0

/-- Nontrivial separating witnesses for `Group.IsOddBounded` on `Multiplicative (ZMod 3)`. -/
theorem exists_nontrivial_isOddBounded_witnesses :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      (∃ f : Multiplicative (ZMod 3) → ℝ, IsOddBounded 1 f ∧ f ≠ 0) ∧
      (∃ f : Multiplicative (ZMod 3) → ℝ, ∀ C : ℝ, ¬IsOddBounded C f) :=
  ⟨inferInstance,
    ⟨zmod3Sign, isOddBounded_zmod3Sign, fun h0 ↦ by
      have h1 := congrFun h0 (Multiplicative.ofAdd (1 : ZMod 3))
      norm_num at h1⟩,
    ⟨fun _ ↦ 1, not_isOddBounded_const_one⟩⟩

end OddBoundedWitnesses

end Group

namespace Monoid.CoprodI

section Rolli

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Rolli's word-sum function on the indexed free product `Monoid.CoprodI G`, summing `f l.1 l.2`
over the letters of the unique reduced normal-form word `(Word.equiv w).toList`. -/
noncomputable def rolliQuasimorphism (f : ∀ i, G i → ℝ) (w : CoprodI G) : ℝ := by
  classical exact ((Word.equiv w).toList.map fun l ↦ f l.1 l.2).sum

/-- Definitional unfolding of `Monoid.CoprodI.rolliQuasimorphism`. -/
theorem rolliQuasimorphism_def (f : ∀ i, G i → ℝ) (w : CoprodI G) :
    rolliQuasimorphism f w = by
      classical exact ((Word.equiv w).toList.map fun l ↦ f l.1 l.2).sum := rfl

/-- Evaluation of `rolliQuasimorphism f` on the product `u.prod` of any reduced word `u : Word G`.
-/
theorem rolliQuasimorphism_word_prod (f : ∀ i, G i → ℝ) (u : Word G) :
    rolliQuasimorphism f u.prod = (u.toList.map fun l ↦ f l.1 l.2).sum := by
  classical
  have hu : Word.equiv u.prod = u := Word.equiv.apply_symm_apply u
  rw [rolliQuasimorphism_def, hu]

/-- Evaluation of `rolliQuasimorphism f` on any nonempty reduced word `nw : NeWord G i j`. -/
theorem rolliQuasimorphism_neWord_prod (f : ∀ i, G i → ℝ) {i j : ι} (nw : NeWord G i j) :
    rolliQuasimorphism f nw.prod = (nw.toList.map fun l ↦ f l.1 l.2).sum :=
  rolliQuasimorphism_word_prod f nw.toWord

/-- `rolliQuasimorphism f` vanishes at the identity `1`. -/
@[simp, grind =] theorem rolliQuasimorphism_one (f : ∀ i, G i → ℝ) :
    rolliQuasimorphism f 1 = 0 := by
  simpa using rolliQuasimorphism_word_prod f (Word.empty (M := G))

/-- On a nontrivial factor element `g ≠ 1`, `rolliQuasimorphism f (of g) = f i g`. -/
theorem rolliQuasimorphism_of_ne_one (f : ∀ i, G i → ℝ) {i : ι} {g : G i} (hg : g ≠ 1) :
    rolliQuasimorphism f (of g) = f i g := by
  simpa using rolliQuasimorphism_neWord_prod f (NeWord.singleton g hg)

/-- When `f i 1 = 0`, `rolliQuasimorphism f (of g) = f i g` for every `g : G i`. -/
theorem rolliQuasimorphism_of (f : ∀ i, G i → ℝ) {i : ι} (h1 : f i 1 = 0) (g : G i) :
    rolliQuasimorphism f (of g) = f i g := by
  by_cases hg : g = 1
  · subst hg; simp [h1]
  · exact rolliQuasimorphism_of_ne_one f hg

private lemma neWord_inv_sum {f : ∀ i, G i → ℝ} (hodd : ∀ i (g : G i), f i g⁻¹ = -f i g)
    {i j : ι} (nw : NeWord G i j) :
    (nw.inv.toList.map fun l ↦ f l.1 l.2).sum = -(nw.toList.map fun l ↦ f l.1 l.2).sum := by
  induction nw with
  | singleton x hx => simp [NeWord.inv, hodd]
  | append w₁ hne w₂ ih₁ ih₂ =>
    simp only [NeWord.inv, NeWord.toList, List.map_append, List.sum_append, ih₁, ih₂]
    ring

/-- When every factor map `f i` is odd, `rolliQuasimorphism f` is odd on `Monoid.CoprodI G`. -/
theorem rolliQuasimorphism_inv {f : ∀ i, G i → ℝ} (hodd : ∀ i (g : G i), f i g⁻¹ = -f i g)
    (w : CoprodI G) : rolliQuasimorphism f w⁻¹ = -rolliQuasimorphism f w := by
  classical
  by_cases hw : Word.equiv w = Word.empty
  · have h1 : w = 1 := by simpa [Word.equiv] using congrArg Word.equiv.symm hw
    subst h1; simp
  · obtain ⟨i, j, nw, hnw⟩ := NeWord.of_word (Word.equiv w) hw
    have hw_eq : w = nw.prod := by
      have hprod : (Word.equiv w).prod = w := Word.equiv.symm_apply_apply w
      rw [← hprod, ← hnw]; rfl
    rw [hw_eq, ← NeWord.inv_prod, rolliQuasimorphism_neWord_prod, rolliQuasimorphism_neWord_prod,
      neWord_inv_sum hodd]

private lemma isChain_append_replace_last {α : Type*} {R : α → α → Prop}
    {p : List α} {a a' : α} (h : (p ++ [a]).IsChain R) (hR : ∀ x, R x a → R x a') :
    (p ++ [a']).IsChain R := by
  induction p with
  | nil => exact List.isChain_singleton a'
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h ⊢
      exact ⟨hR x h.1, List.isChain_singleton a'⟩
    | cons y t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private lemma rolli_defect_words {C : ℝ} (hC : 0 ≤ C) {f : ∀ i, G i → ℝ}
    (hf : ∀ i, Group.IsOddBounded C (f i)) :
    ∀ (m : ℕ) (u v : Word G), u.toList.length = m →
      |rolliQuasimorphism f (u.prod * v.prod) - rolliQuasimorphism f u.prod -
        rolliQuasimorphism f v.prod| ≤ 3 * C := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hlen
    rcases hu : u.toList.eq_nil_or_concat with hnil | ⟨p, a, hpa⟩
    · have hu1 : u.prod = 1 := by simp [Word.prod, hnil]
      rw [hu1, one_mul, rolliQuasimorphism_one]; simp; linarith
    · rw [List.concat_eq_append] at hpa
      rcases hv : v.toList with _ | ⟨b, q⟩
      · have hv1 : v.prod = 1 := by simp [Word.prod, hv]
        rw [hv1, mul_one, rolliQuasimorphism_one]; simp; linarith
      · have ha_ne : a.2 ≠ 1 := u.ne_one a (hpa ▸ List.mem_append_right p List.mem_cons_self)
        have hb_ne : b.2 ≠ 1 := v.ne_one b (hv ▸ List.mem_cons_self)
        have hp_chain : (p ++ [a]).IsChain fun l l' ↦ l.1 ≠ l'.1 := hpa ▸ u.chain_ne
        have hq_chain : (b :: q).IsChain fun l l' ↦ l.1 ≠ l'.1 := hv ▸ v.chain_ne
        let u' : Word G :=
          { toList := p
            ne_one := fun z hz ↦ u.ne_one z (hpa ▸ List.mem_append_left [a] hz)
            chain_ne := hp_chain.left_of_append }
        let v' : Word G :=
          { toList := q
            ne_one := fun z hz ↦ v.ne_one z (hv ▸ List.mem_cons_of_mem b hz)
            chain_ne := hq_chain.tail }
        have hu_prod : u.prod = u'.prod * of a.2 := by
          simp [Word.prod, u', hpa, List.map_append, List.prod_append]
        have hv_prod : v.prod = of b.2 * v'.prod := by
          simp [Word.prod, v', hv, List.map_cons, List.prod_cons]
        have hu_sum : rolliQuasimorphism f u.prod = rolliQuasimorphism f u'.prod + f a.1 a.2 := by
          rw [rolliQuasimorphism_word_prod, rolliQuasimorphism_word_prod]
          simp [u', hpa, List.map_append, List.sum_append]
        have hv_sum : rolliQuasimorphism f v.prod = f b.1 b.2 + rolliQuasimorphism f v'.prod := by
          rw [rolliQuasimorphism_word_prod, rolliQuasimorphism_word_prod]
          simp [v', hv, List.map_cons, List.sum_cons]
        by_cases hab : a.1 = b.1
        · rcases a with ⟨i, g⟩; rcases b with ⟨j, h⟩
          dsimp only at hab; subst hab
          by_cases hgh : g * h = 1
          · have hmul : u.prod * v.prod = u'.prod * v'.prod := by
              rw [hu_prod, hv_prod, mul_assoc, ← mul_assoc (of g), ← of.map_mul, hgh, map_one,
                one_mul]
            have hinv : h = g⁻¹ := eq_inv_of_mul_eq_one_right hgh
            have hcancel : f i g + f i h = 0 := by rw [hinv, (hf i).map_inv]; ring
            have hdiff : rolliQuasimorphism f (u.prod * v.prod) - rolliQuasimorphism f u.prod -
                rolliQuasimorphism f v.prod =
                rolliQuasimorphism f (u'.prod * v'.prod) - rolliQuasimorphism f u'.prod -
                  rolliQuasimorphism f v'.prod := by
              rw [hmul, hu_sum, hv_sum]; linarith
            rw [hdiff]
            have hlt : u'.toList.length < m := by
              have hl : p.length + 1 = m := by simpa [hpa] using hlen
              change p.length < m; omega
            exact ih u'.toList.length hlt u' v' rfl
          · let c : Σ k, G k := ⟨i, g * h⟩
            let w : Word G :=
              { toList := (p ++ [c]) ++ q
                ne_one := fun z hz ↦ by
                  simp only [List.mem_append, List.mem_singleton] at hz
                  rcases hz with (hzp | rfl) | hzq
                  · exact u'.ne_one z hzp
                  · exact hgh
                  · exact v'.ne_one z hzq
                chain_ne := by
                  refine List.IsChain.append
                    (isChain_append_replace_last hp_chain fun x hx ↦ hx) v'.chain_ne ?_
                  intro x hx y hy
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])] at hx
                  simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
                  subst hx
                  exact (List.isChain_cons.mp hq_chain).1 y hy }
            have hw_prod : w.prod = u.prod * v.prod := by
              rw [hu_prod, hv_prod]
              simp only [Word.prod, w, c, List.map_append, List.map_singleton, List.prod_append,
                List.prod_singleton, of.map_mul, mul_assoc]
              rfl
            have hw_sum : rolliQuasimorphism f (u.prod * v.prod) =
                rolliQuasimorphism f u'.prod + f i (g * h) + rolliQuasimorphism f v'.prod := by
              rw [← hw_prod, rolliQuasimorphism_word_prod, rolliQuasimorphism_word_prod,
                rolliQuasimorphism_word_prod]
              simp [w, c, u', v', List.map_append, List.sum_append, add_assoc]
            have hdiff : rolliQuasimorphism f (u.prod * v.prod) - rolliQuasimorphism f u.prod -
                rolliQuasimorphism f v.prod = f i (g * h) - f i g - f i h := by
              rw [hw_sum, hu_sum, hv_sum]; ring
            rw [hdiff]
            exact (hf i).isQuasimorphismWith.2 g h
        · let w : Word G :=
            { toList := u.toList ++ v.toList
              ne_one := fun z hz ↦ by
                rcases List.mem_append.mp hz with hzu | hzv
                · exact u.ne_one z hzu
                · exact v.ne_one z hzv
              chain_ne := by
                refine List.IsChain.append u.chain_ne v.chain_ne ?_
                intro x hx y hy
                rw [hpa, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])] at hx
                simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
                rw [hv] at hy
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                subst hx; subst hy; exact hab }
          have hw_prod : w.prod = u.prod * v.prod := by
            simp [Word.prod, w, List.map_append, List.prod_append]
          have hw_sum : rolliQuasimorphism f (u.prod * v.prod) =
              rolliQuasimorphism f u.prod + rolliQuasimorphism f v.prod := by
            rw [← hw_prod, rolliQuasimorphism_word_prod, rolliQuasimorphism_word_prod,
              rolliQuasimorphism_word_prod]
            simp [w, List.map_append, List.sum_append]
          rw [hw_sum]; simp; linarith

/-- **Rolli's Free Product Quasimorphism Theorem**: if `0 ≤ C` and every `f i : G i → ℝ` is
`C`-odd-bounded, then `Monoid.CoprodI.rolliQuasimorphism f` is a `(3 * C)`-quasimorphism on
`Monoid.CoprodI G`. -/
theorem isQuasimorphismWith_rolliQuasimorphism {C : ℝ} (hC : 0 ≤ C) {f : ∀ i, G i → ℝ}
    (hf : ∀ i, Group.IsOddBounded C (f i)) :
    Group.IsQuasimorphismWith (3 * C) (rolliQuasimorphism f) := by
  classical
  refine ⟨by linarith, fun x y ↦ ?_⟩
  have hx : (Word.equiv x).prod = x := Word.equiv.symm_apply_apply x
  have hy : (Word.equiv y).prod = y := Word.equiv.symm_apply_apply y
  simpa only [hx, hy] using rolli_defect_words hC hf _ (Word.equiv x) (Word.equiv y) rfl

/-- Under the hypotheses of Rolli's theorem, `rolliQuasimorphism f` is a quasimorphism. -/
theorem isQuasimorphism_rolliQuasimorphism {C : ℝ} (hC : 0 ≤ C) {f : ∀ i, G i → ℝ}
    (hf : ∀ i, Group.IsOddBounded C (f i)) :
    Group.IsQuasimorphism (rolliQuasimorphism f) :=
  (isQuasimorphismWith_rolliQuasimorphism hC hf).isQuasimorphism

/-- Defect bound `def(rolliQuasimorphism f) ≤ 3 * C` for `C`-odd-bounded factor maps. -/
theorem quasimorphismDefect_rolliQuasimorphism_le {C : ℝ} (hC : 0 ≤ C) {f : ∀ i, G i → ℝ}
    (hf : ∀ i, Group.IsOddBounded C (f i)) :
    Group.quasimorphismDefect (rolliQuasimorphism f) ≤ 3 * C := by
  have hqm := isQuasimorphismWith_rolliQuasimorphism hC hf
  exact (hqm.isQuasimorphism.quasimorphismDefect_le_iff hqm.1).mpr hqm

end Rolli

end Monoid.CoprodI

namespace Monoid.Coprod

section BinaryRolli

universe u

/-- Two-element `Bool`-indexed group family selecting `G₀` at `false` and `G₁` at `true`. -/
abbrev boolGroupFamily (G₀ G₁ : Type u) : Bool → Type u
  | false => G₀
  | true => G₁

/-- Factorwise group structure on `Monoid.Coprod.boolGroupFamily G₀ G₁`. -/
instance instGroupBoolGroupFamily (G₀ G₁ : Type u) [Group G₀] [Group G₁] :
    ∀ b : Bool, Group (boolGroupFamily G₀ G₁ b)
  | false => inferInstanceAs (Group G₀)
  | true => inferInstanceAs (Group G₁)

/-- Factorwise real-valued map pairing `f₀ : G₀ → ℝ` and `f₁ : G₁ → ℝ` on
`Monoid.Coprod.boolGroupFamily G₀ G₁`. -/
def boolGroupMap {G₀ G₁ : Type u} (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) :
    ∀ b : Bool, boolGroupFamily G₀ G₁ b → ℝ
  | false => f₀
  | true => f₁

/-- Rolli's word-sum function on the binary free product `Monoid.Coprod G₀ G₁`, induced via the
canonical isomorphism `Monoid.coprodIBoolEquiv`. -/
noncomputable def rolliQuasimorphism {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) (w : Coprod G₀ G₁) : ℝ :=
  CoprodI.rolliQuasimorphism (boolGroupMap f₀ f₁)
    ((Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm w)

/-- Definitional unfolding of `Monoid.Coprod.rolliQuasimorphism`. -/
theorem rolliQuasimorphism_def {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) (w : Coprod G₀ G₁) :
    rolliQuasimorphism f₀ f₁ w =
      CoprodI.rolliQuasimorphism (boolGroupMap f₀ f₁)
        ((Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm w) := rfl

/-- `Monoid.Coprod.rolliQuasimorphism` vanishes at `1`. -/
@[simp, grind =] theorem rolliQuasimorphism_one {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) : rolliQuasimorphism f₀ f₁ 1 = 0 := by simp [rolliQuasimorphism]

/-- On a nontrivial left factor `g₀ ≠ 1`, `rolliQuasimorphism f₀ f₁ (inl g₀) = f₀ g₀`. -/
theorem rolliQuasimorphism_inl_ne_one {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) {g₀ : G₀} (hg₀ : g₀ ≠ 1) :
    rolliQuasimorphism f₀ f₁ (inl g₀) = f₀ g₀ := by
  rw [rolliQuasimorphism_def, Monoid.coprodIBoolEquiv_symm_apply_inl]
  exact CoprodI.rolliQuasimorphism_of_ne_one (boolGroupMap f₀ f₁) (i := false) hg₀

/-- When `f₀ 1 = 0`, `rolliQuasimorphism f₀ f₁ (inl g₀) = f₀ g₀` for all `g₀ : G₀`. -/
theorem rolliQuasimorphism_inl {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) (h0 : f₀ 1 = 0) (g₀ : G₀) :
    rolliQuasimorphism f₀ f₁ (inl g₀) = f₀ g₀ := by
  rw [rolliQuasimorphism_def, Monoid.coprodIBoolEquiv_symm_apply_inl]
  exact CoprodI.rolliQuasimorphism_of (boolGroupMap f₀ f₁) (i := false) h0 g₀

/-- On a nontrivial right factor `g₁ ≠ 1`, `rolliQuasimorphism f₀ f₁ (inr g₁) = f₁ g₁`. -/
theorem rolliQuasimorphism_inr_ne_one {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) {g₁ : G₁} (hg₁ : g₁ ≠ 1) :
    rolliQuasimorphism f₀ f₁ (inr g₁) = f₁ g₁ := by
  rw [rolliQuasimorphism_def, Monoid.coprodIBoolEquiv_symm_apply_inr]
  exact CoprodI.rolliQuasimorphism_of_ne_one (boolGroupMap f₀ f₁) (i := true) hg₁

/-- When `f₁ 1 = 0`, `rolliQuasimorphism f₀ f₁ (inr g₁) = f₁ g₁` for all `g₁ : G₁`. -/
theorem rolliQuasimorphism_inr {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) (h1 : f₁ 1 = 0) (g₁ : G₁) :
    rolliQuasimorphism f₀ f₁ (inr g₁) = f₁ g₁ := by
  rw [rolliQuasimorphism_def, Monoid.coprodIBoolEquiv_symm_apply_inr]
  exact CoprodI.rolliQuasimorphism_of (boolGroupMap f₀ f₁) (i := true) h1 g₁

/-- When `f₀` and `f₁` are odd, `Monoid.Coprod.rolliQuasimorphism f₀ f₁` is odd. -/
theorem rolliQuasimorphism_inv {G₀ G₁ : Type u} [Group G₀] [Group G₁] {f₀ : G₀ → ℝ} {f₁ : G₁ → ℝ}
    (h₀ : ∀ g : G₀, f₀ g⁻¹ = -f₀ g) (h₁ : ∀ g : G₁, f₁ g⁻¹ = -f₁ g) (w : Coprod G₀ G₁) :
    rolliQuasimorphism f₀ f₁ w⁻¹ = -rolliQuasimorphism f₀ f₁ w := by
  rw [rolliQuasimorphism_def, map_inv, rolliQuasimorphism_def]
  exact CoprodI.rolliQuasimorphism_inv (f := boolGroupMap f₀ f₁)
    (fun b ↦ match b with | false => h₀ | true => h₁) _

/-- **Binary Rolli Theorem**: if `f₀` and `f₁` are `C`-odd-bounded, then
`Monoid.Coprod.rolliQuasimorphism f₀ f₁` is a `(3 * C)`-quasimorphism on `Monoid.Coprod G₀ G₁`. -/
theorem isQuasimorphismWith_rolliQuasimorphism {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    {C : ℝ} {f₀ : G₀ → ℝ} {f₁ : G₁ → ℝ}
    (hf₀ : Group.IsOddBounded C f₀) (hf₁ : Group.IsOddBounded C f₁) :
    Group.IsQuasimorphismWith (3 * C) (rolliQuasimorphism f₀ f₁) :=
  (CoprodI.isQuasimorphismWith_rolliQuasimorphism hf₀.1 (f := boolGroupMap f₀ f₁) fun b ↦
      match b with | false => hf₀ | true => hf₁).comp_monoidHom
    (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm.toMonoidHom

/-- Binary Rolli quasimorphism predicate corollary. -/
theorem isQuasimorphism_rolliQuasimorphism {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    {C : ℝ} {f₀ : G₀ → ℝ} {f₁ : G₁ → ℝ}
    (hf₀ : Group.IsOddBounded C f₀) (hf₁ : Group.IsOddBounded C f₁) :
    Group.IsQuasimorphism (rolliQuasimorphism f₀ f₁) :=
  (isQuasimorphismWith_rolliQuasimorphism hf₀ hf₁).isQuasimorphism

/-- Binary Rolli defect bound `def(rolliQuasimorphism f₀ f₁) ≤ 3 * C`. -/
theorem quasimorphismDefect_rolliQuasimorphism_le {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    {C : ℝ} {f₀ : G₀ → ℝ} {f₁ : G₁ → ℝ}
    (hf₀ : Group.IsOddBounded C f₀) (hf₁ : Group.IsOddBounded C f₁) :
    Group.quasimorphismDefect (rolliQuasimorphism f₀ f₁) ≤ 3 * C := by
  have hqm := isQuasimorphismWith_rolliQuasimorphism hf₀ hf₁
  exact (hqm.isQuasimorphism.quasimorphismDefect_le_iff hqm.1).mpr hqm

private def alternatingList {G₀ G₁ : Type u} :
    List (G₀ × G₁) → List (Σ b : Bool, boolGroupFamily G₀ G₁ b)
  | [] => []
  | (a, b) :: rest => ⟨false, a⟩ :: ⟨true, b⟩ :: alternatingList rest

private lemma alternatingList_ne_one {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (l : List (G₀ × G₁)) (hl : ∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) :
    ∀ z ∈ alternatingList l, z.2 ≠ 1 := by
  induction l with
  | nil => simp [alternatingList]
  | cons p rest ih =>
    intro z hz; simp only [alternatingList, List.mem_cons] at hz
    have hp := hl p List.mem_cons_self
    rcases hz with rfl | rfl | hz'
    · exact hp.1
    · exact hp.2
    · exact ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)) z hz'

private lemma alternatingList_chain_ne {G₀ G₁ : Type u} (l : List (G₀ × G₁)) :
    (alternatingList l).IsChain fun x y ↦ x.1 ≠ y.1 := by
  induction l with
  | nil => exact List.isChain_nil
  | cons p rest ih =>
    cases rest with
    | nil => exact List.isChain_cons_cons.mpr ⟨Bool.false_ne_true, List.isChain_singleton _⟩
    | cons q rest' =>
      simp only [alternatingList, List.isChain_cons_cons] at ih ⊢
      exact ⟨Bool.false_ne_true, Bool.false_ne_true.symm, ih⟩

private lemma alternatingList_prod {G₀ G₁ : Type u} [Group G₀] [Group G₁] (l : List (G₀ × G₁)) :
    ((alternatingList l).map fun z ↦ CoprodI.of z.2).prod =
      (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm
        ((l.map fun p ↦ inl p.1 * inr p.2).prod) := by
  induction l with
  | nil => simp [alternatingList]
  | cons p rest ih =>
    simp only [alternatingList, List.map_cons, List.prod_cons, ih]
    rw [map_mul, map_mul, Monoid.coprodIBoolEquiv_symm_apply_inl,
      Monoid.coprodIBoolEquiv_symm_apply_inr, mul_assoc]

private lemma alternatingList_sum {G₀ G₁ : Type u} (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ)
    (l : List (G₀ × G₁)) :
    ((alternatingList l).map fun z ↦ boolGroupMap f₀ f₁ z.1 z.2).sum =
      (l.map fun p ↦ f₀ p.1 + f₁ p.2).sum := by
  induction l with
  | nil => simp [alternatingList]
  | cons p rest ih => simp only [alternatingList, List.map_cons, List.sum_cons, ih, add_assoc]; rfl

/-- Exact evaluation of `Monoid.Coprod.rolliQuasimorphism f₀ f₁` on an alternating product
`inl a₁ * inr b₁ * ... * inl aₖ * inr bₖ` with nontrivial letters `aᵢ ≠ 1` and `bᵢ ≠ 1`. -/
theorem rolliQuasimorphism_alternating_prod {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (f₀ : G₀ → ℝ) (f₁ : G₁ → ℝ) (l : List (G₀ × G₁)) (hl : ∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) :
    rolliQuasimorphism f₀ f₁ ((l.map fun p ↦ inl p.1 * inr p.2).prod) =
      (l.map fun p ↦ f₀ p.1 + f₁ p.2).sum := by
  let u : CoprodI.Word (boolGroupFamily G₀ G₁) :=
    ⟨alternatingList l, alternatingList_ne_one l hl, alternatingList_chain_ne l⟩
  have hu : u.prod = (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm
      ((l.map fun p ↦ inl p.1 * inr p.2).prod) := alternatingList_prod l
  rw [rolliQuasimorphism_def, ← hu, CoprodI.rolliQuasimorphism_word_prod]
  exact alternatingList_sum f₀ f₁ l

private lemma list_false_true_alternating {G₀ G₁ : Type u} [Group G₀] [Group G₁] :
    ∀ (n : ℕ) (l : List (Σ b : Bool, boolGroupFamily G₀ G₁ b)),
      l.length = n → (∀ z ∈ l, z.2 ≠ 1) → (l.IsChain fun x y ↦ x.1 ≠ y.1) →
      (∀ h : l ≠ [], (l.head h).1 = false ∧ (l.getLast h).1 = true) →
      ∃ pairs : List (G₀ × G₁), (∀ p ∈ pairs, p.1 ≠ 1 ∧ p.2 ≠ 1) ∧
        (l.map fun z ↦ CoprodI.of z.2).prod =
          (Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)).symm
            ((pairs.map fun p ↦ inl p.1 * inr p.2).prod) ∧ (l ≠ [] → pairs ≠ []) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hne1 hchain hfb
    cases l with
    | nil => exact ⟨[], by simp, by simp, fun h ↦ (h rfl).elim⟩
    | cons a t =>
      have hhead : a.1 = false := (hfb (List.cons_ne_nil a t)).1
      cases t with
      | nil => exact absurd (hhead ▸ (hfb (List.cons_ne_nil a [])).2) Bool.false_ne_true
      | cons b rest =>
        have hab : a.1 ≠ b.1 := (List.isChain_cons_cons.mp hchain).1
        have hb_idx : b.1 = true := by cases hbi : b.1 <;> simp_all
        rcases a with ⟨ia, ga⟩; rcases b with ⟨ib, gb⟩
        dsimp only at hhead hb_idx; subst hhead; subst hb_idx
        have hga : ga ≠ 1 := hne1 ⟨false, ga⟩ List.mem_cons_self
        have hgb : gb ≠ 1 := hne1 ⟨true, gb⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrest_fb : ∀ h : rest ≠ [], (rest.head h).1 = false ∧ (rest.getLast h).1 = true := by
          intro hrest
          have hc2 := (List.isChain_cons_cons.mp hchain).2
          have hfirst : (rest.head hrest).1 = false := by
            rcases rest with _ | ⟨c, rest'⟩
            · exact (hrest rfl).elim
            · have hbc : true ≠ c.1 := (List.isChain_cons_cons.mp hc2).1
              cases hci : c.1 <;> simp_all
          have hlast : (rest.getLast hrest).1 = true := by
            have hgl := (hfb (List.cons_ne_nil _ _)).2
            rwa [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hrest] at hgl
          exact ⟨hfirst, hlast⟩
        obtain ⟨pairs, hp_ne, hp_prod, _⟩ := ih rest.length
          (by simp only [List.length_cons] at hlen; omega) rest rfl
          (fun z hz ↦ hne1 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          (List.isChain_cons_cons.mp hchain).2.tail hrest_fb
        refine ⟨(ga, gb) :: pairs, fun p hp ↦ ?_, ?_, fun _ ↦ List.cons_ne_nil _ _⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hga, hgb⟩
          · exact hp_ne p hp'
        · simp only [List.map_cons, List.prod_cons, hp_prod]
          rw [map_mul, map_mul, Monoid.coprodIBoolEquiv_symm_apply_inl,
            Monoid.coprodIBoolEquiv_symm_apply_inr, mul_assoc]

private lemma isChain_append_singleton_rel {α : Type*} {R : α → α → Prop}
    {l : List α} (hl : l ≠ []) {c : α} (h : (l ++ [c]).IsChain R) : R (l.getLast hl) c := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simpa using h
    | cons b t' =>
      rw [List.getLast_cons (List.cons_ne_nil b t')]
      exact ih (List.cons_ne_nil b t') (by simpa [List.cons_append] using h.tail)

private lemma length_of_smul_le_succ {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    [∀ b, DecidableEq (boolGroupFamily G₀ G₁ b)] {b : Bool} (g : boolGroupFamily G₀ G₁ b)
    (u : CoprodI.Word (boolGroupFamily G₀ G₁)) :
    (CoprodI.Word.equiv (CoprodI.of g * u.prod)).toList.length ≤ u.toList.length + 1 := by
  have h1 : CoprodI.Word.equiv (CoprodI.of g * u.prod) = CoprodI.of g • u := by
    change (CoprodI.of g * u.prod) • CoprodI.Word.empty = CoprodI.of g • u
    rw [mul_smul]; exact congrArg (CoprodI.of g • ·) (CoprodI.Word.equiv.apply_symm_apply u)
  rw [h1, CoprodI.Word.of_smul_def, CoprodI.Word.rcons]
  have htail : (CoprodI.Word.equivPair b u).tail.toList.length ≤ u.toList.length := by
    have hw := congrArg (fun v : CoprodI.Word (boolGroupFamily G₀ G₁) ↦ v.toList.length)
      ((CoprodI.Word.equivPair b).symm_apply_apply u)
    rw [CoprodI.Word.equivPair_symm, CoprodI.Word.rcons] at hw
    split_ifs at hw <;> simp [← hw]
  split_ifs
  · exact htail.trans (Nat.le_succ _)
  · simpa using Nat.succ_le_succ htail

/-- **Cyclically Reduced Conjugacy Normal Form in Binary Free Products**: every element
`w : Monoid.Coprod G₀ G₁` is conjugate either to `inl g₀`, to `inr g₁`, or to a nonempty
alternating product `inl a₁ * inr b₁ * ... * inl aₖ * inr bₖ` with `aᵢ ≠ 1` and `bᵢ ≠ 1`. -/
theorem exists_isConj_inl_or_inr_or_alternating_prod {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    (w : Coprod G₀ G₁) :
    (∃ g₀ : G₀, IsConj w (inl g₀)) ∨ (∃ g₁ : G₁, IsConj w (inr g₁)) ∨
    (∃ l : List (G₀ × G₁), l ≠ [] ∧ (∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) ∧
      IsConj w ((l.map fun p ↦ inl p.1 * inr p.2).prod)) := by
  classical
  let e := Monoid.coprodIBoolEquiv (boolGroupFamily G₀ G₁)
  suffices ∀ (m : ℕ) (x : CoprodI (boolGroupFamily G₀ G₁)),
      (CoprodI.Word.equiv x).toList.length = m →
      (∃ g₀ : G₀, IsConj (e x) (inl g₀)) ∨ (∃ g₁ : G₁, IsConj (e x) (inr g₁)) ∨
      (∃ l : List (G₀ × G₁), l ≠ [] ∧ (∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) ∧
        IsConj (e x) ((l.map fun p ↦ inl p.1 * inr p.2).prod)) by
    have h := this _ (e.symm w) rfl; rwa [e.apply_symm_apply] at h
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hlen
    have hx_prod : (CoprodI.Word.equiv x).prod = x := CoprodI.Word.equiv.symm_apply_apply x
    rcases wx : CoprodI.Word.equiv x with ⟨l, hne1, hchain⟩
    cases l with
    | nil =>
      have hx1 : x = 1 := by rw [← hx_prod, wx]; rfl
      exact Or.inl ⟨1, by rw [hx1, map_one, map_one]⟩
    | cons a tail =>
      rcases tail with _ | ⟨b, tail'⟩
      · have hx_eq : x = CoprodI.of a.2 := by rw [← hx_prod, wx]; simp [CoprodI.Word.prod]
        rcases a with ⟨ia, ga⟩; cases ia
        · exact Or.inl ⟨ga, by rw [hx_eq, Monoid.coprodIBoolEquiv_apply_of_false]⟩
        · exact Or.inr (Or.inl ⟨ga, by rw [hx_eq, Monoid.coprodIBoolEquiv_apply_of_true]⟩)
      · obtain ⟨mid, c, hbt⟩ : ∃ mid c, b :: tail' = mid ++ [c] :=
          (List.eq_nil_or_concat (b :: tail')).resolve_left (List.cons_ne_nil _ _)
            |>.imp fun _ ↦ Exists.imp fun _ h ↦ h.trans List.concat_eq_append
        have hl_eq : a :: b :: tail' = a :: (mid ++ [c]) := congrArg (List.cons a) hbt
        by_cases hac : a.1 = c.1
        · let u : CoprodI.Word (boolGroupFamily G₀ G₁) :=
            ⟨mid, fun z hz ↦ hne1 z (hl_eq ▸ List.mem_cons_of_mem a (List.mem_append_left _ hz)),
              by rw [hl_eq] at hchain; exact hchain.tail.left_of_append⟩
          have hu_len : u.toList.length + 2 = m := by rw [← hlen, wx]; simp [u, hl_eq]
          have hx_decomp : x = CoprodI.of a.2 * u.prod * CoprodI.of c.2 := by
            rw [← hx_prod, wx]
            simp [CoprodI.Word.prod, u, hl_eq, List.map_append, List.prod_append, mul_assoc]
          have hconj : IsConj x (CoprodI.of c.2 * x * (CoprodI.of c.2)⁻¹) :=
            isConj_iff.mpr ⟨CoprodI.of c.2, rfl⟩
          let g' : boolGroupFamily G₀ G₁ c.1 := c.2 * (hac ▸ a.2)
          have hof_a : CoprodI.of a.2 = CoprodI.of (hac ▸ a.2 : boolGroupFamily G₀ G₁ c.1) := by
            rcases a with ⟨ia, ga⟩; dsimp at hac; subst hac; rfl
          have hx'_eq : CoprodI.of c.2 * x * (CoprodI.of c.2)⁻¹ = CoprodI.of g' * u.prod := by
            rw [hx_decomp, hof_a]
            calc CoprodI.of c.2 * (CoprodI.of (hac ▸ a.2 : boolGroupFamily G₀ G₁ c.1) * u.prod *
                    CoprodI.of c.2) * (CoprodI.of c.2)⁻¹
                = (CoprodI.of c.2 * CoprodI.of (hac ▸ a.2 : boolGroupFamily G₀ G₁ c.1)) * u.prod *
                    (CoprodI.of c.2 * (CoprodI.of c.2)⁻¹) := by simp [mul_assoc]
              _ = CoprodI.of g' * u.prod := by rw [← CoprodI.of.map_mul, mul_inv_cancel, mul_one]
          have hx'_len : (CoprodI.Word.equiv (CoprodI.of g' * u.prod)).toList.length < m := by
            have hle := length_of_smul_le_succ g' u; omega
          have heconj : IsConj (e x) (e (CoprodI.of g' * u.prod)) :=
            hx'_eq ▸ e.toMonoidHom.map_isConj hconj
          rcases ih _ hx'_len (CoprodI.of g' * u.prod) rfl with
            ⟨g₀, hc⟩ | ⟨g₁, hc⟩ | ⟨pairs, hp_ne, hp_cond, hc⟩
          · exact Or.inl ⟨g₀, heconj.trans hc⟩
          · exact Or.inr (Or.inl ⟨g₁, heconj.trans hc⟩)
          · exact Or.inr (Or.inr ⟨pairs, hp_ne, hp_cond, heconj.trans hc⟩)
        · right; right
          cases ha_idx : a.1
          · have hc_idx : c.1 = true := by
              cases hci : c.1
              · exact (hac (ha_idx.trans hci.symm)).elim
              · rfl
            have hfb : ∀ h : (a :: b :: tail') ≠ [],
                ((a :: b :: tail').head h).1 = false ∧ ((a :: b :: tail').getLast h).1 = true := by
              intro _; refine ⟨ha_idx, ?_⟩
              have hgl : (a :: b :: tail').getLast (List.cons_ne_nil _ _) = c := by
                simp only [hl_eq, ← List.cons_append, List.getLast_append_singleton]
              rw [hgl, hc_idx]
            obtain ⟨pairs, hp_cond, hp_prod, hp_ne⟩ :=
              list_false_true_alternating _ (a :: b :: tail') rfl hne1 hchain hfb
            have hx_eq : e x = (pairs.map fun p ↦ inl p.1 * inr p.2).prod := by
              have h1 : x = e.symm ((pairs.map fun p ↦ inl p.1 * inr p.2).prod) := by
                rw [← hx_prod, wx]; exact hp_prod
              have h2 := congrArg e h1; rwa [e.apply_symm_apply] at h2
            exact ⟨pairs, hp_ne (List.cons_ne_nil _ _), hp_cond, hx_eq ▸ IsConj.refl _⟩
          · have hc_idx : c.1 = false := by
              cases hci : c.1
              · rfl
              · exact (hac (ha_idx.trans hci.symm)).elim
            let l' : List (Σ k : Bool, boolGroupFamily G₀ G₁ k) := c :: a :: mid
            have hl'_ne1 : ∀ z ∈ l', z.2 ≠ 1 := fun z hz ↦ by
              rcases List.mem_cons.mp hz with rfl | hz1
              · exact hne1 z
                  (hl_eq ▸ List.mem_cons_of_mem a (List.mem_append_right _ List.mem_cons_self))
              · rcases List.mem_cons.mp hz1 with rfl | hzm
                · exact hne1 z List.mem_cons_self
                · exact hne1 z (hl_eq ▸ List.mem_cons_of_mem a (List.mem_append_left _ hzm))
            have hl'_chain : l'.IsChain fun x y ↦ x.1 ≠ y.1 := by
              have hc_am : (a :: mid).IsChain fun x y ↦ x.1 ≠ y.1 := by
                rw [hl_eq, ← List.cons_append] at hchain; exact hchain.left_of_append
              exact List.isChain_cons_cons.mpr ⟨Ne.symm hac, hc_am⟩
            have hlast_am : ((a :: mid).getLast (List.cons_ne_nil a mid)).1 = true := by
              have hc_full : ((a :: mid) ++ [c]).IsChain fun x y ↦ x.1 ≠ y.1 := by
                rwa [List.cons_append, ← hl_eq]
              have hlast_ne := isChain_append_singleton_rel (List.cons_ne_nil a mid) hc_full
              cases hli : ((a :: mid).getLast (List.cons_ne_nil a mid)).1
              · exact (hlast_ne (hli.trans hc_idx.symm)).elim
              · rfl
            have hfb : ∀ h : l' ≠ [], (l'.head h).1 = false ∧ (l'.getLast h).1 = true := fun _ ↦
              ⟨hc_idx, by rw [List.getLast_cons (List.cons_ne_nil a mid)]; exact hlast_am⟩
            obtain ⟨pairs, hp_cond, hp_prod, hp_ne⟩ :=
              list_false_true_alternating _ l' rfl hl'_ne1 hl'_chain hfb
            have hx_decomp : x = ((a :: mid).map fun z ↦ CoprodI.of z.2).prod * CoprodI.of c.2 := by
              rw [← hx_prod, wx]
              simp only [CoprodI.Word.prod, hl_eq, List.map_cons, List.map_append, List.map_nil,
                List.prod_cons, List.prod_append, List.prod_nil, mul_one, mul_assoc]
            have hconj_eq : CoprodI.of c.2 * x * (CoprodI.of c.2)⁻¹ =
                (l'.map fun z ↦ CoprodI.of z.2).prod := by
              rw [hx_decomp]
              simp only [l', List.map_cons, List.prod_cons, mul_assoc, mul_inv_cancel, mul_one]
            have hconj : IsConj x (e.symm ((pairs.map fun p ↦ inl p.1 * inr p.2).prod)) :=
              isConj_iff.mpr ⟨CoprodI.of c.2, by rw [hconj_eq, hp_prod]⟩
            exact ⟨pairs, hp_ne (List.cons_ne_nil _ _), hp_cond, by
              simpa only [MulEquiv.coe_toMonoidHom, e.apply_symm_apply] using
                e.toMonoidHom.map_isConj hconj⟩

end BinaryRolli

end Monoid.Coprod
