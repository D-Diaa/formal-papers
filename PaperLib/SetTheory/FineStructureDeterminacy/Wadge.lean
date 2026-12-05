module

public import PaperLib.SetTheory.FineStructureDeterminacy.BanachMazur

/-!
# Lipschitz and Wadge Reducibility, Wadge's Lemma, and the Martin–Monk Theorem
Causal (`1`-Lipschitz) and contractive self-maps on `ℕ → A`, Lipschitz and Wadge reducibilities
with preorder, complement-duality, and strict-reduction rigidity laws, interleaved comparison games
and Wadge's semi-linear ordering lemma (including unconditional ZFC semi-linearity on the open
Boolean algebra), the Martin–Monk well-foundedness theorem for pointclasses with Baire-measurable
Cantor pullbacks, unconditional ZFC well-foundedness of `<_L` on the open Boolean algebra, and the
infinite ascending clopen hierarchy `(C_k)_{k ∈ ℕ}` bounded strictly below `C_ω` on Baire space
`ℕ → ℕ`.

## Main declarations
- `Descriptive.IsCausalMap`, `Descriptive.IsContractiveMap`,
  `Descriptive.IsContractiveMap.isCausalMap`, `Descriptive.IsCausalMap.continuous`,
  `Descriptive.LipschitzReducible`, `Descriptive.LipschitzStrictLT`, `Descriptive.LipschitzEquiv`,
  `Descriptive.IsLipschitzSelfDual`, `Descriptive.WadgeReducible`, `Descriptive.WadgeStrictLT`,
  `Descriptive.WadgeEquiv`, `Descriptive.IsWadgeSelfDual`.
- `Descriptive.evenSubseq`, `Descriptive.oddSubseq`, `Descriptive.interleaveSeq`,
  `Descriptive.lipschitzPayoff`, `Descriptive.exists_isWinningTwo_lipschitzPayoff_iff`,
  `Descriptive.exists_isWinningOne_lipschitzPayoff_iff`,
  `Descriptive.IsDetermined.lipschitzReducible_or_compl`,
  `Descriptive.IsDetermined.wadgeReducible_or_compl`,
  `Descriptive.IsOpenBooleanComb.isDetermined_lipschitzPayoff`,
  `Descriptive.IsOpenBooleanComb.lipschitzReducible_or_compl`.
- `Descriptive.wellFoundedOn_lipschitzStrictLT`,
  `Descriptive.not_exists_lipschitzStrictLT_descending`,
  `Descriptive.wellFoundedOn_lipschitzStrictLT_of_banachMazur`,
  `Descriptive.wellFoundedOn_lipschitzStrictLT_isOpenBooleanComb`,
  `Descriptive.wellFoundedOn_lipschitzStrictLT_isClopen`,
  `Descriptive.baireClopenChain`, `Descriptive.baireClopenOmega`,
  `Descriptive.lipschitzStrictLT_baireClopenChain_succ`,
  `Descriptive.lipschitzStrictLT_baireClopenChain_omega`.
-/

@[expose] public section

open Filter Function PiNat Set TopologicalSpace Topology

namespace Descriptive

private lemma apply_eq_of_seqPrefix_eq {α : Type*} {x y : ℕ → α} {n i : ℕ} (hi : i < n)
    (h : seqPrefix x n = seqPrefix y n) : x i = y i := by
  simpa [getElem_seqPrefix x n i (by simpa using hi),
    getElem_seqPrefix y n i (by simpa using hi), hi] using congrArg (fun l ↦ l[i]?) h

private lemma seqPrefix_eq_of_le {α : Type*} {x y : ℕ → α} {m n : ℕ} (hmn : m ≤ n)
    (h : seqPrefix x n = seqPrefix y n) : seqPrefix x m = seqPrefix y m :=
  List.ext_getElem (by simp) fun i hi₁ _ ↦ by
    rw [getElem_seqPrefix, getElem_seqPrefix]
    exact apply_eq_of_seqPrefix_eq (Nat.lt_of_lt_of_le (by simpa using hi₁) hmn) h

section CausalAndReductions

section PureSetTheory

variable {A : Type*}

/-- A map `f : (ℕ → A) → (ℕ → A)` is **causal** (`1`-Lipschitz) if `seqPrefix x n = seqPrefix y n`
implies `seqPrefix (f x) n = seqPrefix (f y) n` for all `x, y : ℕ → A` and `n : ℕ`. -/
def IsCausalMap (f : (ℕ → A) → (ℕ → A)) : Prop :=
  ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n → seqPrefix (f x) n = seqPrefix (f y) n

lemma isCausalMap_def (f : (ℕ → A) → (ℕ → A)) : IsCausalMap f =
    ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n →
      seqPrefix (f x) n = seqPrefix (f y) n := rfl

@[simp, grind =] lemma isCausalMap_iff {f : (ℕ → A) → (ℕ → A)} : IsCausalMap f ↔
    ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n →
      seqPrefix (f x) n = seqPrefix (f y) n := Iff.rfl

lemma IsCausalMap.apply_congr {f : (ℕ → A) → (ℕ → A)} (hf : IsCausalMap f) {x y : ℕ → A} {n : ℕ}
    (h : seqPrefix x (n + 1) = seqPrefix y (n + 1)) : f x n = f y n := by
  simpa using congrArg (fun l ↦ l[n]?) (hf (n + 1) h)

/-- A map `f : (ℕ → A) → (ℕ → A)` is **contractive** if `seqPrefix x n = seqPrefix y n` implies
`seqPrefix (f x) (n + 1) = seqPrefix (f y) (n + 1)` for all `x, y : ℕ → A` and `n : ℕ`. -/
def IsContractiveMap (f : (ℕ → A) → (ℕ → A)) : Prop :=
  ∀ ⦃x y : ℕ → A⦄ (n : ℕ),
    seqPrefix x n = seqPrefix y n → seqPrefix (f x) (n + 1) = seqPrefix (f y) (n + 1)

lemma isContractiveMap_def (f : (ℕ → A) → (ℕ → A)) : IsContractiveMap f =
    ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n →
      seqPrefix (f x) (n + 1) = seqPrefix (f y) (n + 1) := rfl

@[simp, grind =] lemma isContractiveMap_iff {f : (ℕ → A) → (ℕ → A)} : IsContractiveMap f ↔
    ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n →
      seqPrefix (f x) (n + 1) = seqPrefix (f y) (n + 1) := Iff.rfl

lemma IsContractiveMap.apply_congr {f : (ℕ → A) → (ℕ → A)} (hf : IsContractiveMap f)
    {x y : ℕ → A} {n : ℕ} (h : seqPrefix x n = seqPrefix y n) : f x n = f y n := by
  simpa using congrArg (fun l ↦ l[n]?) (hf n h)

lemma isContractiveMap_iff_forall_apply_congr {f : (ℕ → A) → (ℕ → A)} :
    IsContractiveMap f ↔
      ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x n = seqPrefix y n → f x n = f y n := by
  refine ⟨fun hf _ _ n h ↦ hf.apply_congr h, fun hf x y n h ↦ ?_⟩
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [getElem_seqPrefix, getElem_seqPrefix]
  exact hf i (seqPrefix_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi₁)) h)

lemma isCausalMap_iff_forall_apply_congr {f : (ℕ → A) → (ℕ → A)} :
    IsCausalMap f ↔
      ∀ ⦃x y : ℕ → A⦄ (n : ℕ), seqPrefix x (n + 1) = seqPrefix y (n + 1) → f x n = f y n := by
  refine ⟨fun hf _ _ n h ↦ hf.apply_congr h, fun hf x y n h ↦ ?_⟩
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [getElem_seqPrefix, getElem_seqPrefix]
  exact hf i (seqPrefix_eq_of_le (Nat.succ_le_of_lt (by simpa using hi₁)) h)

/-- Every contractive self-map on `ℕ → A` is causal. -/
theorem IsContractiveMap.isCausalMap {f : (ℕ → A) → (ℕ → A)} (hf : IsContractiveMap f) :
    IsCausalMap f :=
  isCausalMap_iff_forall_apply_congr.mpr fun _ _ n h ↦
    hf.apply_congr (seqPrefix_eq_of_le (Nat.le_succ n) h)

@[grind .] lemma isCausalMap_id : IsCausalMap (id : (ℕ → A) → (ℕ → A)) :=
  fun _ _ _ h ↦ h

lemma IsCausalMap.comp {g f : (ℕ → A) → (ℕ → A)} (hg : IsCausalMap g) (hf : IsCausalMap f) :
    IsCausalMap (g ∘ f) :=
  fun _ _ n h ↦ hg n (hf n h)

lemma IsContractiveMap.comp_isCausalMap {g f : (ℕ → A) → (ℕ → A)} (hg : IsContractiveMap g)
    (hf : IsCausalMap f) : IsContractiveMap (g ∘ f) :=
  fun _ _ n h ↦ hg n (hf n h)

lemma IsCausalMap.comp_isContractiveMap {g f : (ℕ → A) → (ℕ → A)} (hg : IsCausalMap g)
    (hf : IsContractiveMap f) : IsContractiveMap (g ∘ f) :=
  fun _ _ n h ↦ hg (n + 1) (hf n h)

/-- `X` is **Lipschitz reducible** to `Y` (`X ≤_L Y`) if `f ⁻¹' Y = X` for some causal map `f`. -/
def LipschitzReducible (X Y : Set (ℕ → A)) : Prop :=
  ∃ f : (ℕ → A) → (ℕ → A), IsCausalMap f ∧ f ⁻¹' Y = X

lemma lipschitzReducible_def (X Y : Set (ℕ → A)) :
    LipschitzReducible X Y = ∃ f : (ℕ → A) → (ℕ → A), IsCausalMap f ∧ f ⁻¹' Y = X := rfl

@[grind =] lemma lipschitzReducible_iff {X Y : Set (ℕ → A)} :
    LipschitzReducible X Y ↔ ∃ f : (ℕ → A) → (ℕ → A), IsCausalMap f ∧ f ⁻¹' Y = X := Iff.rfl

/-- Strict Lipschitz reducibility `X <_L Y` (`X ≤_L Y ∧ ¬ Y ≤_L X`). -/
def LipschitzStrictLT (X Y : Set (ℕ → A)) : Prop :=
  LipschitzReducible X Y ∧ ¬ LipschitzReducible Y X

lemma lipschitzStrictLT_def (X Y : Set (ℕ → A)) :
    LipschitzStrictLT X Y = (LipschitzReducible X Y ∧ ¬ LipschitzReducible Y X) := rfl

@[simp, grind =] lemma lipschitzStrictLT_iff {X Y : Set (ℕ → A)} :
    LipschitzStrictLT X Y ↔ LipschitzReducible X Y ∧ ¬ LipschitzReducible Y X := Iff.rfl

/-- Mutual Lipschitz equivalence `X ≡_L Y` (`X ≤_L Y ∧ Y ≤_L X`). -/
def LipschitzEquiv (X Y : Set (ℕ → A)) : Prop :=
  LipschitzReducible X Y ∧ LipschitzReducible Y X

@[simp, grind =] lemma lipschitzEquiv_iff {X Y : Set (ℕ → A)} :
    LipschitzEquiv X Y ↔ LipschitzReducible X Y ∧ LipschitzReducible Y X := Iff.rfl

/-- A set `X ⊆ (ℕ → A)` is **Lipschitz self-dual** if `X ≤_L Xᶜ`. -/
def IsLipschitzSelfDual (X : Set (ℕ → A)) : Prop :=
  LipschitzReducible X Xᶜ

@[simp, grind =] lemma isLipschitzSelfDual_iff {X : Set (ℕ → A)} :
    IsLipschitzSelfDual X ↔ LipschitzReducible X Xᶜ := Iff.rfl

/-- Reflexivity of `LipschitzReducible`. -/
@[refl, simp, grind .] theorem lipschitzReducible_refl (X : Set (ℕ → A)) :
    LipschitzReducible X X := ⟨id, isCausalMap_id, rfl⟩

/-- Transitivity of `LipschitzReducible`. -/
theorem LipschitzReducible.trans {X Y Z : Set (ℕ → A)} (hXY : LipschitzReducible X Y)
    (hYZ : LipschitzReducible Y Z) : LipschitzReducible X Z := by
  rcases hXY with ⟨f, hf, hfXY⟩; rcases hYZ with ⟨g, hg, hgYZ⟩
  exact ⟨g ∘ f, hg.comp hf, by rw [preimage_comp, hgYZ, hfXY]⟩

/-- Strict-order instance on `LipschitzStrictLT` for `Set.WellFoundedOn` compatibility. -/
instance instIsStrictOrderLipschitzStrictLT : IsStrictOrder (Set (ℕ → A)) LipschitzStrictLT where
  toIrrefl := ⟨fun _ h ↦ h.2 h.1⟩
  toIsTrans := ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun hZX ↦ h₁.2 (h₂.1.trans hZX)⟩⟩

/-- Equivalence `Setoid` generated by `LipschitzEquiv`. -/
def lipschitzEquivSetoid (A : Type*) : Setoid (Set (ℕ → A)) where
  r := LipschitzEquiv
  iseqv := ⟨fun X ↦ ⟨lipschitzReducible_refl X, lipschitzReducible_refl X⟩,
    fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Complement symmetry `Xᶜ ≤_L Yᶜ ↔ X ≤_L Y`. -/
@[simp, grind =] theorem lipschitzReducible_compl_iff {X Y : Set (ℕ → A)} :
    LipschitzReducible Xᶜ Yᶜ ↔ LipschitzReducible X Y := by
  refine ⟨fun ⟨f, hf, hpre⟩ ↦ ⟨f, hf, ?_⟩, fun ⟨f, hf, hpre⟩ ↦ ⟨f, hf, ?_⟩⟩
  · rw [preimage_compl] at hpre; exact compl_inj_iff.mp hpre
  · rw [preimage_compl, hpre]

/-- **Strict-reduction rigidity for `<_L`**: if `X <_L Y`, then `¬ LipschitzReducible Yᶜ X`. -/
theorem LipschitzStrictLT.not_lipschitzReducible_compl {X Y : Set (ℕ → A)}
    (h : LipschitzStrictLT X Y) : ¬ LipschitzReducible Yᶜ X := by
  intro hYcX
  have hYXc : LipschitzReducible Y Xᶜ := by
    rw [← lipschitzReducible_compl_iff, compl_compl]; exact hYcX
  have hXcYc : LipschitzReducible Xᶜ Yᶜ := lipschitzReducible_compl_iff.mpr h.1
  exact h.2 ((hYXc.trans hXcYc).trans hYcX)

end PureSetTheory

section Topological

variable {A : Type*} [TopologicalSpace A]

/-- Over a discrete alphabet `A`, every causal map `f : (ℕ → A) → (ℕ → A)` is continuous. -/
theorem IsCausalMap.continuous [DiscreteTopology A] {f : (ℕ → A) → (ℕ → A)}
    (hf : IsCausalMap f) : Continuous f := by
  refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hnhds : wordCylinder (seqPrefix x (n + 1)) ∈ 𝓝 x :=
    (isOpen_wordCylinder _).mem_nhds (self_mem_wordCylinder_seqPrefix x (n + 1))
  have h_eq : ∀ᶠ y : ℕ → A in 𝓝 x, f y n = f x n := by
    filter_upwards [hnhds] with y hy
    have hpy := mem_wordCylinder_iff_seqPrefix_eq.mp hy
    rw [length_seqPrefix] at hpy
    exact hf.apply_congr hpy
  exact tendsto_const_nhds.congr' (h_eq.mono fun _ hy ↦ hy.symm)

/-- Over a discrete alphabet `A`, every contractive map `f : (ℕ → A) → (ℕ → A)` is continuous. -/
theorem IsContractiveMap.continuous [DiscreteTopology A] {f : (ℕ → A) → (ℕ → A)}
    (hf : IsContractiveMap f) : Continuous f :=
  hf.isCausalMap.continuous

/-- `X` is **Wadge reducible** to `Y` (`X ≤_W Y`) if `f ⁻¹' Y = X` for some continuous map `f`. -/
def WadgeReducible (X Y : Set (ℕ → A)) : Prop :=
  ∃ f : (ℕ → A) → (ℕ → A), Continuous f ∧ f ⁻¹' Y = X

lemma wadgeReducible_def (X Y : Set (ℕ → A)) :
    WadgeReducible X Y = ∃ f : (ℕ → A) → (ℕ → A), Continuous f ∧ f ⁻¹' Y = X := rfl

@[grind =] lemma wadgeReducible_iff {X Y : Set (ℕ → A)} :
    WadgeReducible X Y ↔ ∃ f : (ℕ → A) → (ℕ → A), Continuous f ∧ f ⁻¹' Y = X := Iff.rfl

/-- Strict Wadge reducibility `X <_W Y` (`X ≤_W Y ∧ ¬ Y ≤_W X`). -/
def WadgeStrictLT (X Y : Set (ℕ → A)) : Prop :=
  WadgeReducible X Y ∧ ¬ WadgeReducible Y X

lemma wadgeStrictLT_def (X Y : Set (ℕ → A)) :
    WadgeStrictLT X Y = (WadgeReducible X Y ∧ ¬ WadgeReducible Y X) := rfl

@[simp, grind =] lemma wadgeStrictLT_iff {X Y : Set (ℕ → A)} :
    WadgeStrictLT X Y ↔ WadgeReducible X Y ∧ ¬ WadgeReducible Y X := Iff.rfl

/-- Mutual Wadge equivalence `X ≡_W Y` (`X ≤_W Y ∧ Y ≤_W X`). -/
def WadgeEquiv (X Y : Set (ℕ → A)) : Prop :=
  WadgeReducible X Y ∧ WadgeReducible Y X

@[simp, grind =] lemma wadgeEquiv_iff {X Y : Set (ℕ → A)} :
    WadgeEquiv X Y ↔ WadgeReducible X Y ∧ WadgeReducible Y X := Iff.rfl

/-- A set `X ⊆ (ℕ → A)` is **Wadge self-dual** if `X ≤_W Xᶜ`. -/
def IsWadgeSelfDual (X : Set (ℕ → A)) : Prop :=
  WadgeReducible X Xᶜ

@[simp, grind =] lemma isWadgeSelfDual_iff {X : Set (ℕ → A)} :
    IsWadgeSelfDual X ↔ WadgeReducible X Xᶜ := Iff.rfl

/-- Over a discrete alphabet `A`, Lipschitz reducibility implies Wadge reducibility. -/
theorem LipschitzReducible.wadgeReducible [DiscreteTopology A] {X Y : Set (ℕ → A)}
    (h : LipschitzReducible X Y) : WadgeReducible X Y :=
  let ⟨f, hf, hpre⟩ := h; ⟨f, hf.continuous, hpre⟩

/-- Reflexivity of `WadgeReducible`. -/
@[refl, simp, grind .] theorem wadgeReducible_refl (X : Set (ℕ → A)) :
    WadgeReducible X X := ⟨id, continuous_id, rfl⟩

/-- Transitivity of `WadgeReducible`. -/
theorem WadgeReducible.trans {X Y Z : Set (ℕ → A)} (hXY : WadgeReducible X Y)
    (hYZ : WadgeReducible Y Z) : WadgeReducible X Z := by
  rcases hXY with ⟨f, hf, hfXY⟩; rcases hYZ with ⟨g, hg, hgYZ⟩
  exact ⟨g ∘ f, hg.comp hf, by rw [preimage_comp, hgYZ, hfXY]⟩

/-- Strict-order instance on `WadgeStrictLT`. -/
instance instIsStrictOrderWadgeStrictLT : IsStrictOrder (Set (ℕ → A)) WadgeStrictLT where
  toIrrefl := ⟨fun _ h ↦ h.2 h.1⟩
  toIsTrans := ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun hZX ↦ h₁.2 (h₂.1.trans hZX)⟩⟩

/-- Equivalence `Setoid` generated by `WadgeEquiv`. -/
def wadgeEquivSetoid : Setoid (Set (ℕ → A)) where
  r := WadgeEquiv
  iseqv := ⟨fun X ↦ ⟨wadgeReducible_refl X, wadgeReducible_refl X⟩,
    fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Complement symmetry `Xᶜ ≤_W Yᶜ ↔ X ≤_W Y`. -/
@[simp, grind =] theorem wadgeReducible_compl_iff {X Y : Set (ℕ → A)} :
    WadgeReducible Xᶜ Yᶜ ↔ WadgeReducible X Y := by
  refine ⟨fun ⟨f, hf, hpre⟩ ↦ ⟨f, hf, ?_⟩, fun ⟨f, hf, hpre⟩ ↦ ⟨f, hf, ?_⟩⟩
  · rw [preimage_compl] at hpre; exact compl_inj_iff.mp hpre
  · rw [preimage_compl, hpre]

/-- **Strict-reduction rigidity for `<_W`**: if `X <_W Y`, then `¬ WadgeReducible Yᶜ X`. -/
theorem WadgeStrictLT.not_wadgeReducible_compl {X Y : Set (ℕ → A)}
    (h : WadgeStrictLT X Y) : ¬ WadgeReducible Yᶜ X := by
  intro hYcX
  have hYXc : WadgeReducible Y Xᶜ := by
    rw [← wadgeReducible_compl_iff, compl_compl]; exact hYcX
  have hXcYc : WadgeReducible Xᶜ Yᶜ := wadgeReducible_compl_iff.mpr h.1
  exact h.2 ((hYXc.trans hXcYc).trans hYcX)

end Topological

end CausalAndReductions

section WadgeComparisonGames

variable {A : Type*}

/-- Even-coordinate subsequence `evenSubseq z k = z (2 * k)` of an infinite play `z : ℕ → A`. -/
def evenSubseq (z : ℕ → A) (k : ℕ) : A := z (2 * k)

lemma evenSubseq_def (z : ℕ → A) : evenSubseq z = fun k ↦ z (2 * k) := rfl

@[simp, grind =] lemma evenSubseq_apply (z : ℕ → A) (k : ℕ) : evenSubseq z k = z (2 * k) := rfl

/-- Odd-coordinate subsequence `oddSubseq z k = z (2 * k + 1)` of an infinite play `z : ℕ → A`. -/
def oddSubseq (z : ℕ → A) (k : ℕ) : A := z (2 * k + 1)

lemma oddSubseq_def (z : ℕ → A) : oddSubseq z = fun k ↦ z (2 * k + 1) := rfl

@[simp, grind =] lemma oddSubseq_apply (z : ℕ → A) (k : ℕ) : oddSubseq z k = z (2 * k + 1) := rfl

/-- Binary interleaving of two sequences `x, y : ℕ → A` placing `x k` at `2 * k` and `y k` at
`2 * k + 1`. -/
def interleaveSeq (x y : ℕ → A) (n : ℕ) : A :=
  if n % 2 = 0 then x (n / 2) else y (n / 2)

lemma interleaveSeq_def (x y : ℕ → A) :
    interleaveSeq x y = fun n ↦ if n % 2 = 0 then x (n / 2) else y (n / 2) := rfl

@[simp, grind =] lemma interleaveSeq_two_mul (x y : ℕ → A) (k : ℕ) :
    interleaveSeq x y (2 * k) = x k := by simp [interleaveSeq]

@[simp, grind =] lemma interleaveSeq_two_mul_add_one (x y : ℕ → A) (k : ℕ) :
    interleaveSeq x y (2 * k + 1) = y k := by
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [interleaveSeq, hm, hd]

@[simp, grind =] lemma evenSubseq_interleaveSeq (x y : ℕ → A) :
    evenSubseq (interleaveSeq x y) = x := funext fun k ↦ interleaveSeq_two_mul x y k

@[simp, grind =] lemma oddSubseq_interleaveSeq (x y : ℕ → A) :
    oddSubseq (interleaveSeq x y) = y := funext fun k ↦ interleaveSeq_two_mul_add_one x y k

@[simp, grind =] lemma interleaveSeq_evenSubseq_oddSubseq (z : ℕ → A) :
    interleaveSeq (evenSubseq z) (oddSubseq z) = z := by
  ext n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp

@[simp, grind =] lemma evenSubseq_playAgainstTwo (τ : PlayerTwoStrategy A) (a : ℕ → A) :
    evenSubseq (playAgainstTwo τ a) = a := funext fun k ↦ playAgainstTwo_two_mul τ a k

@[simp, grind =] lemma oddSubseq_playAgainstOne (σ : PlayerOneStrategy A) (b : ℕ → A) :
    oddSubseq (playAgainstOne σ b) = b := funext fun k ↦ playAgainstOne_two_mul_add_one σ b k

/-- Continuity of `evenSubseq : (ℕ → A) → (ℕ → A)`. -/
@[fun_prop] theorem continuous_evenSubseq [TopologicalSpace A] :
    Continuous (evenSubseq : (ℕ → A) → (ℕ → A)) :=
  continuous_pi fun k ↦ continuous_apply (2 * k)

/-- Continuity of `oddSubseq : (ℕ → A) → (ℕ → A)`. -/
@[fun_prop] theorem continuous_oddSubseq [TopologicalSpace A] :
    Continuous (oddSubseq : (ℕ → A) → (ℕ → A)) :=
  continuous_pi fun k ↦ continuous_apply (2 * k + 1)

/-- Continuity of `fun p : (ℕ → A) × (ℕ → A) ↦ interleaveSeq p.1 p.2`. -/
@[fun_prop] theorem continuous_interleaveSeq [TopologicalSpace A] :
    Continuous (fun p : (ℕ → A) × (ℕ → A) ↦ interleaveSeq p.1 p.2) := by
  refine continuous_pi fun n ↦ ?_
  by_cases hn : n % 2 = 0
  · have hc : Continuous (fun p : (ℕ → A) × (ℕ → A) ↦ p.1 (n / 2)) :=
      (continuous_apply (n / 2)).comp continuous_fst
    simpa [interleaveSeq, hn] using hc
  · have hc : Continuous (fun p : (ℕ → A) × (ℕ → A) ↦ p.2 (n / 2)) :=
      (continuous_apply (n / 2)).comp continuous_snd
    simpa [interleaveSeq, hn] using hc

/-- The **Lipschitz comparison payoff** `L(X, Y) = {z | evenSubseq z ∈ X ↔ oddSubseq z ∉ Y}`. -/
def lipschitzPayoff (X Y : Set (ℕ → A)) : Set (ℕ → A) :=
  {z : ℕ → A | evenSubseq z ∈ X ↔ oddSubseq z ∉ Y}

lemma lipschitzPayoff_def (X Y : Set (ℕ → A)) :
    lipschitzPayoff X Y = {z : ℕ → A | evenSubseq z ∈ X ↔ oddSubseq z ∉ Y} := rfl

@[simp, grind =] lemma mem_lipschitzPayoff_iff {X Y : Set (ℕ → A)} {z : ℕ → A} :
    z ∈ lipschitzPayoff X Y ↔ (evenSubseq z ∈ X ↔ oddSubseq z ∉ Y) := Iff.rfl

/-- `lipschitzPayoff X Y` equals the symmetric difference of `evenSubseq ⁻¹' X` and
`oddSubseq ⁻¹' Y`. -/
theorem lipschitzPayoff_eq_symmDiff (X Y : Set (ℕ → A)) :
    lipschitzPayoff X Y = symmDiff (evenSubseq ⁻¹' X) (oddSubseq ⁻¹' Y) := by
  ext z; simp only [mem_lipschitzPayoff_iff, mem_symmDiff, mem_preimage]; tauto

/-- **Player II Lipschitz Game Equivalence**: Player II has a winning strategy in
`G(A, lipschitzPayoff X Y)` if and only if `LipschitzReducible X Y`. -/
theorem exists_isWinningTwo_lipschitzPayoff_iff {X Y : Set (ℕ → A)} :
    (∃ τ : PlayerTwoStrategy A, IsWinningTwo (lipschitzPayoff X Y) τ) ↔
      LipschitzReducible X Y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    let f : (ℕ → A) → (ℕ → A) := fun x ↦ oddSubseq (playAgainstTwo τ x)
    have hf_causal : IsCausalMap f :=
      isCausalMap_iff_forall_apply_congr.mpr fun x y k hxy ↦
        playAgainstTwo_two_mul_add_one_congr τ fun i hi ↦ by
          have hi_lt : i < k + 1 := Nat.lt_succ_of_le hi
          simpa [getElem_seqPrefix x (k + 1) i (by simpa using hi_lt),
            getElem_seqPrefix y (k + 1) i (by simpa using hi_lt), hi_lt] using
            congrArg (fun l ↦ l[i]?) hxy
    refine ⟨f, hf_causal, Set.ext fun x ↦ ?_⟩
    have hwin := isWinningTwo_iff_forall_playAgainstTwo.mp hτ x
    simp only [mem_lipschitzPayoff_iff, evenSubseq_playAgainstTwo] at hwin
    change f x ∈ Y ↔ x ∈ X
    tauto
  · rintro ⟨f, hf, rfl⟩
    let τ : PlayerTwoStrategy A := fun s ↦
      let k := s.1.length / 2
      have h0 : 0 < s.1.length := by rcases s.2 with ⟨m, hm⟩; omega
      let d : A := s.1[0]'h0
      let x_s : ℕ → A := fun i ↦ if hi : 2 * i < s.1.length then s.1[2 * i]'hi else d
      f x_s k
    refine ⟨τ, isWinningTwo_iff.mpr fun z hz hmem ↦ ?_⟩
    have hf_eq : oddSubseq z = f (evenSubseq z) := by
      ext k
      rw [oddSubseq_apply, followsTwo_iff.mp hz k]
      dsimp only [τ]
      have hdiv : (seqPrefix z (2 * k + 1)).length / 2 = k := by rw [length_seqPrefix]; omega
      let x_k : ℕ → A := fun i ↦
        if hi : 2 * i < (seqPrefix z (2 * k + 1)).length then (seqPrefix z (2 * k + 1))[2 * i]'hi
        else (seqPrefix z (2 * k + 1))[0]'(by simp)
      change f x_k _ = f (evenSubseq z) k
      rw [hdiv]
      refine hf.apply_congr (List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_)
      rw [getElem_seqPrefix, getElem_seqPrefix]
      have hi_lt : 2 * i < (seqPrefix z (2 * k + 1)).length := by
        have : i < k + 1 := by simpa using hi₁
        rw [length_seqPrefix]; omega
      dsimp only [x_k]; rw [dite_eq_left hi_lt, getElem_seqPrefix, evenSubseq_apply]
    rw [mem_lipschitzPayoff_iff, hf_eq, mem_preimage] at hmem
    tauto

/-- Over any alphabet `A`, a winning strategy for Player I in `G(A, lipschitzPayoff X Y)` induces
a contractive map `g : (ℕ → A) → (ℕ → A)` satisfying `g ⁻¹' X = Yᶜ`. -/
theorem exists_contractive_of_isWinningOne_lipschitzPayoff {X Y : Set (ℕ → A)}
    (h : ∃ σ : PlayerOneStrategy A, IsWinningOne (lipschitzPayoff X Y) σ) :
    ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X = Yᶜ := by
  rcases h with ⟨σ, hσ⟩
  let g : (ℕ → A) → (ℕ → A) := fun y ↦ evenSubseq (playAgainstOne σ y)
  have hg : IsContractiveMap g :=
    isContractiveMap_iff_forall_apply_congr.mpr fun x y k hxy ↦
      playAgainstOne_two_mul_congr σ fun i hi ↦ by
        simpa [getElem_seqPrefix x k i (by simpa using hi),
          getElem_seqPrefix y k i (by simpa using hi), hi] using congrArg (fun l ↦ l[i]?) hxy
  refine ⟨g, hg, Set.ext fun y ↦ ?_⟩
  have hwin := isWinningOne_iff_forall_playAgainstOne.mp hσ y
  simpa [g] using hwin

/-- **Player I Lipschitz Game Equivalence**: over a nonempty alphabet `A`, Player I has a winning
strategy in `G(A, lipschitzPayoff X Y)` if and only if there exists a contractive map
`g : (ℕ → A) → (ℕ → A)` with `g ⁻¹' X = Yᶜ`. -/
theorem exists_isWinningOne_lipschitzPayoff_iff [Nonempty A] {X Y : Set (ℕ → A)} :
    (∃ σ : PlayerOneStrategy A, IsWinningOne (lipschitzPayoff X Y) σ) ↔
      ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X = Yᶜ := by
  refine ⟨exists_contractive_of_isWinningOne_lipschitzPayoff, ?_⟩
  rintro ⟨g, hg, hpre⟩
  let d : A := Classical.arbitrary A
  let σ : PlayerOneStrategy A := fun s ↦
    let k := s.1.length / 2
    let y_s : ℕ → A := fun i ↦ if hi : 2 * i + 1 < s.1.length then s.1[2 * i + 1]'hi else d
    g y_s k
  refine ⟨σ, isWinningOne_iff.mpr fun z hz ↦ ?_⟩
  have hg_eq : evenSubseq z = g (oddSubseq z) := by
    ext k
    rw [evenSubseq_apply, followsOne_iff.mp hz k]
    dsimp only [σ]
    have hdiv : (seqPrefix z (2 * k)).length / 2 = k := by rw [length_seqPrefix]; omega
    let y_k : ℕ → A := fun i ↦
      if hi : 2 * i + 1 < (seqPrefix z (2 * k)).length then (seqPrefix z (2 * k))[2 * i + 1]'hi
      else d
    change g y_k _ = g (oddSubseq z) k
    rw [hdiv]
    refine hg.apply_congr (List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_)
    rw [getElem_seqPrefix, getElem_seqPrefix]
    have hi_lt : 2 * i + 1 < (seqPrefix z (2 * k)).length := by
      have : i < k := by simpa using hi₁
      rw [length_seqPrefix]; omega
    dsimp only [y_k]; rw [dite_eq_left hi_lt, getElem_seqPrefix, oddSubseq_apply]
  rw [mem_lipschitzPayoff_iff, hg_eq]
  exact Set.ext_iff.mp hpre (oddSubseq z)

/-- **Wadge's Semi-Linear Ordering Lemma (Lipschitz form)**: if `lipschitzPayoff X Y` is determined,
then `LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ`. -/
theorem IsDetermined.lipschitzReducible_or_compl {X Y : Set (ℕ → A)}
    (h : IsDetermined (lipschitzPayoff X Y)) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ := by
  rcases isDetermined_iff.mp h with h1 | h2
  · obtain ⟨g, hg, hpre⟩ := exists_contractive_of_isWinningOne_lipschitzPayoff h1
    refine Or.inr ⟨g, hg.isCausalMap, ?_⟩
    rw [preimage_compl, hpre, compl_compl]
  · exact Or.inl (exists_isWinningTwo_lipschitzPayoff_iff.mp h2)

/-- **Wadge's Semi-Linear Ordering Lemma (Wadge form)**: over a discrete alphabet `A`, if
`lipschitzPayoff X Y` is determined, then `WadgeReducible X Y ∨ WadgeReducible Y Xᶜ`. -/
theorem IsDetermined.wadgeReducible_or_compl [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (h : IsDetermined (lipschitzPayoff X Y)) :
    WadgeReducible X Y ∨ WadgeReducible Y Xᶜ :=
  h.lipschitzReducible_or_compl.imp LipschitzReducible.wadgeReducible
    LipschitzReducible.wadgeReducible

/-- Whenever `X` and `Y` belong to `IsOpenBooleanComb`, so does `lipschitzPayoff X Y`. -/
theorem IsOpenBooleanComb.lipschitzPayoff [TopologicalSpace A] {X Y : Set (ℕ → A)}
    (hX : IsOpenBooleanComb X) (hY : IsOpenBooleanComb Y) :
    IsOpenBooleanComb (Descriptive.lipschitzPayoff X Y) := by
  rw [lipschitzPayoff_eq_symmDiff]
  exact (hX.preimage continuous_evenSubseq).symmDiff (hY.preimage continuous_oddSubseq)

/-- **Unconditional ZFC Determinacy of Open-Boolean Comparison Games**: over a discrete alphabet
`A`, `lipschitzPayoff X Y` is determined for all `IsOpenBooleanComb` sets `X, Y ⊆ (ℕ → A)`. -/
theorem IsOpenBooleanComb.isDetermined_lipschitzPayoff [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX : IsOpenBooleanComb X) (hY : IsOpenBooleanComb Y) :
    IsDetermined (Descriptive.lipschitzPayoff X Y) :=
  (hX.lipschitzPayoff hY).isDetermined

/-- **Unconditional ZFC Semi-Linearity on the Open Boolean Algebra**: over a discrete alphabet `A`,
every pair of `IsOpenBooleanComb` sets `X, Y ⊆ (ℕ → A)` satisfies
`LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ`. -/
theorem IsOpenBooleanComb.lipschitzReducible_or_compl [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX : IsOpenBooleanComb X) (hY : IsOpenBooleanComb Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  (hX.isDetermined_lipschitzPayoff hY).lipschitzReducible_or_compl

/-- Open sets on `ℕ → A` over discrete `A` satisfy `X ≤_L Y ∨ Y ≤_L Xᶜ` in ZFC. -/
theorem _root_.IsOpen.lipschitzReducible_or_compl [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX : IsOpen X) (hY : IsOpen Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  hX.isOpenBooleanComb.lipschitzReducible_or_compl hY.isOpenBooleanComb

/-- Closed sets on `ℕ → A` over discrete `A` satisfy `X ≤_L Y ∨ Y ≤_L Xᶜ` in ZFC. -/
theorem _root_.IsClosed.lipschitzReducible_or_compl [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX : IsClosed X) (hY : IsClosed Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  hX.isOpenBooleanComb.lipschitzReducible_or_compl hY.isOpenBooleanComb

/-- Clopen sets on `ℕ → A` over discrete `A` satisfy `X ≤_L Y ∨ Y ≤_L Xᶜ` in ZFC. -/
theorem _root_.IsClopen.lipschitzReducible_or_compl [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX : IsClopen X) (hY : IsClopen Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  hX.isOpenBooleanComb.lipschitzReducible_or_compl hY.isOpenBooleanComb

end WadgeComparisonGames

section MartinMonkAndHierarchy

section MartinMonk

private def mmChain {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) (z : ℕ → Bool) :
    ℕ → ℕ → ℕ → A
  | 0, _, _ => d
  | m + 1, n, i => f n (z n) (mmChain d f z m (n + 1)) i

private lemma mmChain_eq_of_lt {A : Type*} (d : A) {f : ℕ → Bool → (ℕ → A) → (ℕ → A)}
    (hf : ∀ n b, IsContractiveMap (f n b)) (z : ℕ → Bool) :
    ∀ {k m : ℕ}, k ≤ m → ∀ (n i : ℕ), i < k → mmChain d f z m n i = mmChain d f z k n i
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, m + 1, hkm, n, i, hi => by
    have hk_le : k ≤ m := Nat.le_of_succ_le_succ hkm
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp hi
    have hpref : seqPrefix (mmChain d f z m (n + 1)) i = seqPrefix (mmChain d f z k (n + 1)) i :=
      List.ext_getElem (by simp) fun j hj₁ _ ↦ by
        rw [getElem_seqPrefix, getElem_seqPrefix]
        have hj_lt : j < k := Nat.lt_of_lt_of_le (by simpa using hj₁) hi_le
        exact mmChain_eq_of_lt d hf z hk_le (n + 1) j hj_lt
    exact (hf n (z n)).apply_congr hpref

private def mmLimit {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A))
    (z : ℕ → Bool) (n i : ℕ) : A :=
  mmChain d f z (i + 1) n i

private lemma mmLimit_fixed {A : Type*} (d : A) {f : ℕ → Bool → (ℕ → A) → (ℕ → A)}
    (hf : ∀ n b, IsContractiveMap (f n b)) (z : ℕ → Bool) (n : ℕ) :
    mmLimit d f z n = f n (z n) (mmLimit d f z (n + 1)) := by
  ext i
  change f n (z n) (mmChain d f z i (n + 1)) i = f n (z n) (mmLimit d f z (n + 1)) i
  refine (hf n (z n)).apply_congr (List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_)
  rw [getElem_seqPrefix, getElem_seqPrefix]
  have hj : j < i := by simpa using hj₁
  change mmChain d f z i (n + 1) j = mmChain d f z (j + 1) (n + 1) j
  exact mmChain_eq_of_lt d hf z (Nat.succ_le_of_lt hj) (n + 1) j (Nat.lt_succ_self j)

private lemma mmChain_congr_z {A : Type*} (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) :
    ∀ (m n : ℕ) {z₁ z₂ : ℕ → Bool},
      (∀ r, n ≤ r → r < n + m → z₁ r = z₂ r) → mmChain d f z₁ m n = mmChain d f z₂ m n
  | 0, _, _, _, _ => rfl
  | m + 1, n, z₁, z₂, hz => by
    ext i
    change f n (z₁ n) (mmChain d f z₁ m (n + 1)) i = f n (z₂ n) (mmChain d f z₂ m (n + 1)) i
    rw [hz n le_rfl (by omega),
      mmChain_congr_z d f m (n + 1) fun r hr1 hr2 ↦ hz r (by omega) (by omega)]

private lemma continuous_mmLimit_zero {A : Type*} [TopologicalSpace A]
    (d : A) (f : ℕ → Bool → (ℕ → A) → (ℕ → A)) :
    Continuous (fun z : ℕ → Bool ↦ mmLimit d f z 0) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun z ↦ ?_
  have hnhds : wordCylinder (seqPrefix z (i + 1)) ∈ 𝓝 z :=
    (isOpen_wordCylinder _).mem_nhds (self_mem_wordCylinder_seqPrefix z (i + 1))
  have heq : ∀ᶠ z' : ℕ → Bool in 𝓝 z, mmLimit d f z' 0 i = mmLimit d f z 0 i := by
    filter_upwards [hnhds] with z' hz'
    have hpref := mem_wordCylinder_iff_seqPrefix_eq.mp hz'
    rw [length_seqPrefix] at hpref
    exact congrFun (mmChain_congr_z d f (i + 1) 0 fun r _ hr ↦
      apply_eq_of_seqPrefix_eq (by simpa using hr) hpref) i
  exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Martin–Monk Theorem (no infinite descending `<_L`-chain)**: if every pair `(U, V)` in `Γ` has
determined Lipschitz comparison games `L(U, V)` and `L(Uᶜ, V)` and every continuous Cantor pullback
of an element of `Γ` has the property of Baire, then `Γ` admits no infinite `<_L`-descending
sequence. -/
theorem not_exists_lipschitzStrictLT_descending {A : Type*} [TopologicalSpace A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    ¬ ∃ X : ℕ → Set (ℕ → A), (∀ n, X n ∈ Γ) ∧ ∀ n, LipschitzStrictLT (X (n + 1)) (X n) := by
  classical
  rintro ⟨X, hXΓ, hdesc⟩
  rcases isEmpty_or_nonempty A with hE | hne
  · have hsub : Subsingleton (Set (ℕ → A)) :=
      ⟨fun S T ↦ Set.ext fun x ↦ isEmptyElim (x 0)⟩
    exact (hdesc 0).2 (Subsingleton.elim (X 0) (X 1) ▸ lipschitzReducible_refl _)
  rcases hne with ⟨d⟩
  have hex0 (n : ℕ) :
      ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X n = (X (n + 1))ᶜ := by
    rcases isDetermined_iff.mp (hdet (X n) (hXΓ n) (X (n + 1)) (hXΓ (n + 1))).1 with h1 | h2
    · exact exists_contractive_of_isWinningOne_lipschitzPayoff h1
    · exact False.elim ((hdesc n).2 (exists_isWinningTwo_lipschitzPayoff_iff.mp h2))
  have hex1 (n : ℕ) :
      ∃ g : (ℕ → A) → (ℕ → A), IsContractiveMap g ∧ g ⁻¹' X n = X (n + 1) := by
    have hnot : ¬ LipschitzReducible (X n)ᶜ (X (n + 1)) :=
      (hdesc n).not_lipschitzReducible_compl
    rcases isDetermined_iff.mp (hdet (X n) (hXΓ n) (X (n + 1)) (hXΓ (n + 1))).2 with h1 | h2
    · obtain ⟨g, hg, hpre⟩ := exists_contractive_of_isWinningOne_lipschitzPayoff h1
      rw [preimage_compl] at hpre
      exact ⟨g, hg, compl_inj_iff.mp hpre⟩
    · exact False.elim (hnot (exists_isWinningTwo_lipschitzPayoff_iff.mp h2))
  choose f0 hf0_con hf0_pre using hex0
  choose f1 hf1_con hf1_pre using hex1
  let f : ℕ → Bool → (ℕ → A) → (ℕ → A) := fun n b ↦ if b then f1 n else f0 n
  have hf_con (n : ℕ) (b : Bool) : IsContractiveMap (f n b) := by
    cases b <;> [exact hf0_con n; exact hf1_con n]
  let Φ : (ℕ → Bool) → (ℕ → A) := fun z ↦ mmLimit d f z 0
  have hΦ_cont : Continuous Φ := continuous_mmLimit_zero d f
  let E : Set (ℕ → Bool) := Φ ⁻¹' X 0
  have hflip (m : ℕ) (z : ℕ → Bool) : flipAt m z ∈ E ↔ z ∉ E := by
    have htail : mmLimit d f (flipAt m z) (m + 1) = mmLimit d f z (m + 1) := by
      ext i
      exact congrFun (mmChain_congr_z d f (i + 1) (m + 1) fun r hr _ ↦
        flipAt_apply_of_ne (by omega) z) i
    have hprop : ∀ k ≤ m,
        (mmLimit d f (flipAt m z) (m - k) ∈ X (m - k) ↔
          mmLimit d f z (m - k) ∉ X (m - k)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.sub_zero]
        rw [mmLimit_fixed d hf_con (flipAt m z) m, mmLimit_fixed d hf_con z m, htail,
          flipAt_apply_self]
        let y := mmLimit d f z (m + 1)
        cases hzm : z m
        · have h0 := Set.ext_iff.mp (hf0_pre m) y
          have h1 := Set.ext_iff.mp (hf1_pre m) y
          simp only [f, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mem_preimage,
            mem_compl_iff] at h0 h1 ⊢
          tauto
        · have h0 := Set.ext_iff.mp (hf0_pre m) y
          have h1 := Set.ext_iff.mp (hf1_pre m) y
          simp only [f, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mem_preimage,
            mem_compl_iff] at h0 h1 ⊢
          tauto
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have hprev := ih hk_lt.le
        have hsub_eq : m - k = (m - (k + 1)) + 1 := by omega
        let r := m - (k + 1)
        have hr_lt : r < m := by omega
        have hzr : flipAt m z r = z r := flipAt_apply_of_ne hr_lt.ne z
        change mmLimit d f (flipAt m z) r ∈ X r ↔ mmLimit d f z r ∉ X r
        rw [mmLimit_fixed d hf_con (flipAt m z) r, mmLimit_fixed d hf_con z r, hzr,
          show r + 1 = m - k by omega]
        cases hzb : z r
        · have ha := Set.ext_iff.mp (hf0_pre r) (mmLimit d f (flipAt m z) (m - k))
          have hb := Set.ext_iff.mp (hf0_pre r) (mmLimit d f z (m - k))
          rw [← hsub_eq] at ha hb
          simp only [f, Bool.false_eq_true, ↓reduceIte, mem_preimage, mem_compl_iff] at ha hb ⊢
          dsimp only [f] at hprev
          tauto
        · have ha := Set.ext_iff.mp (hf1_pre r) (mmLimit d f (flipAt m z) (m - k))
          have hb := Set.ext_iff.mp (hf1_pre r) (mmLimit d f z (m - k))
          rw [← hsub_eq] at ha hb
          simp only [f, ↓reduceIte, mem_preimage] at ha hb ⊢
          dsimp only [f] at hprev
          tauto
    simpa [E, Φ] using hprop m le_rfl
  exact not_baireMeasurableSet_of_forall_mem_flipAt_iff_not hflip (hbaire (X 0) (hXΓ 0) Φ hΦ_cont)

/-- **Martin–Monk Well-Foundedness Theorem**: `<_L` is well-founded on any pointclass `Γ` on
`ℕ → A` with determined comparison games `L(U, V)`, `L(Uᶜ, V)` and Baire-measurable continuous
Cantor pullbacks. -/
theorem wellFoundedOn_lipschitzStrictLT {A : Type*} [TopologicalSpace A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbaire : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A),
      Continuous Φ → BaireMeasurableSet (Φ ⁻¹' U)) :
    Γ.WellFoundedOn LipschitzStrictLT := by
  rw [wellFoundedOn_iff_no_descending_seq]
  intro g hgΓ
  exact not_exists_lipschitzStrictLT_descending hdet hbaire
    ⟨g, hgΓ, fun n ↦ g.map_rel_iff.mpr (Nat.lt_succ_self n)⟩

/-- Pure-determinacy corollary of Martin–Monk: localized Banach–Mazur determinacy of continuous
Cantor pullbacks suffices for well-foundedness of `LipschitzStrictLT` on `Γ`. -/
theorem wellFoundedOn_lipschitzStrictLT_of_banachMazur {A : Type*} [TopologicalSpace A]
    {Γ : Set (Set (ℕ → A))}
    (hdet : ∀ U ∈ Γ, ∀ V ∈ Γ,
      IsDetermined (lipschitzPayoff U V) ∧ IsDetermined (lipschitzPayoff Uᶜ V))
    (hbm : ∀ U ∈ Γ, ∀ Φ : (ℕ → Bool) → (ℕ → A), Continuous Φ →
      ∀ u : List Bool, IsDetermined (banachMazurPayoff (shiftSet u (Φ ⁻¹' U)))) :
    Γ.WellFoundedOn LipschitzStrictLT :=
  wellFoundedOn_lipschitzStrictLT hdet fun U hU Φ hΦ ↦
    baireMeasurableSet_of_forall_isDetermined_banachMazur (hbm U hU Φ hΦ)

/-- **Unconditional ZFC Martin–Monk Theorem on the Open Boolean Algebra**: over every discrete
alphabet `A`, `LipschitzStrictLT` is well-founded on `{U : Set (ℕ → A) | IsOpenBooleanComb U}`. -/
theorem wellFoundedOn_lipschitzStrictLT_isOpenBooleanComb {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] :
    {U : Set (ℕ → A) | IsOpenBooleanComb U}.WellFoundedOn LipschitzStrictLT :=
  wellFoundedOn_lipschitzStrictLT
    (fun _ hU _ hV ↦ ⟨hU.isDetermined_lipschitzPayoff hV,
      hU.compl.isDetermined_lipschitzPayoff hV⟩)
    (fun _ hU _ hΦ ↦ (hU.preimage hΦ).measurableSet.baireMeasurableSet)

/-- Over every discrete alphabet `A`, `LipschitzStrictLT` is well-founded on clopen subsets of
`ℕ → A`. -/
theorem wellFoundedOn_lipschitzStrictLT_isClopen {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] :
    {U : Set (ℕ → A) | IsClopen U}.WellFoundedOn LipschitzStrictLT :=
  wellFoundedOn_lipschitzStrictLT_isOpenBooleanComb.subset fun _ hU ↦ hU.isOpenBooleanComb

end MartinMonk

section BaireClopenHierarchy

/-- Recursive clopen chain `(C_k)_{k ∈ ℕ}` on Baire space `ℕ → ℕ`: `C_0 = ∅` and
`C_{k + 1} = {x | (x 0 = 0 ∧ shift x ∈ C_k) ∨ (x 0 = 1 ∧ shift x ∉ C_k)}`. -/
def baireClopenChain : ℕ → Set (ℕ → ℕ)
  | 0 => ∅
  | k + 1 =>
    {x : ℕ → ℕ | (x 0 = 0 ∧ (fun n ↦ x (n + 1)) ∈ baireClopenChain k) ∨
      (x 0 = 1 ∧ (fun n ↦ x (n + 1)) ∉ baireClopenChain k)}

@[simp, grind =] lemma baireClopenChain_zero : baireClopenChain 0 = ∅ := rfl

@[simp, grind =] lemma mem_baireClopenChain_succ_iff {k : ℕ} {x : ℕ → ℕ} :
    x ∈ baireClopenChain (k + 1) ↔
      (x 0 = 0 ∧ (fun n ↦ x (n + 1)) ∈ baireClopenChain k) ∨
      (x 0 = 1 ∧ (fun n ↦ x (n + 1)) ∉ baireClopenChain k) := Iff.rfl

/-- Limit-level clopen subset `C_ω = {x : ℕ → ℕ | x (x 0 + 1) = 0}` on Baire space `ℕ → ℕ`. -/
def baireClopenOmega : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | x (x 0 + 1) = 0}

@[simp, grind =] lemma mem_baireClopenOmega_iff {x : ℕ → ℕ} :
    x ∈ baireClopenOmega ↔ x (x 0 + 1) = 0 := Iff.rfl

/-- Every `baireClopenChain k` (`k : ℕ`) is clopen in Baire space `ℕ → ℕ`. -/
theorem isClopen_baireClopenChain (k : ℕ) : IsClopen (baireClopenChain k) := by
  induction k with
  | zero => exact isClopen_empty
  | succ k ih =>
    have hshift : Continuous (fun x : ℕ → ℕ ↦ fun n ↦ x (n + 1)) :=
      continuous_pi fun n ↦ continuous_apply (n + 1)
    have h0 : IsClopen {x : ℕ → ℕ | x 0 = 0} :=
      (isClopen_discrete ({0} : Set ℕ)).preimage (continuous_apply 0)
    have h1 : IsClopen {x : ℕ → ℕ | x 0 = 1} :=
      (isClopen_discrete ({1} : Set ℕ)).preimage (continuous_apply 0)
    exact (h0.inter (ih.preimage hshift)).union (h1.inter (ih.compl.preimage hshift))

/-- `baireClopenOmega` is clopen in Baire space `ℕ → ℕ`. -/
theorem isClopen_baireClopenOmega : IsClopen baireClopenOmega := by
  have hc : Continuous (fun x : ℕ → ℕ ↦ x (x 0 + 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      have h0 : ∀ᶠ y : ℕ → ℕ in 𝓝 x, y 0 = x 0 := by
        simpa [ContinuousAt, nhds_discrete] using (continuous_apply 0).continuousAt (x := x)
      have h1 : ∀ᶠ y : ℕ → ℕ in 𝓝 x, y (x 0 + 1) = x (x 0 + 1) := by
        simpa [ContinuousAt, nhds_discrete] using
          (continuous_apply (x 0 + 1)).continuousAt (x := x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0, h1] with y hy0 hy1
      rw [hy0, hy1]
  exact (isClopen_discrete ({0} : Set ℕ)).preimage hc

private lemma mem_baireClopenChain_congr (k : ℕ) :
    ∀ ⦃x y : ℕ → ℕ⦄, seqPrefix x k = seqPrefix y k →
      (x ∈ baireClopenChain k ↔ y ∈ baireClopenChain k) := by
  induction k with
  | zero => intro _ _ _; exact Iff.rfl
  | succ k ih =>
    intro x y hxy
    have h0 : x 0 = y 0 := apply_eq_of_seqPrefix_eq (Nat.zero_lt_succ k) hxy
    have htail : seqPrefix (fun n ↦ x (n + 1)) k = seqPrefix (fun n ↦ y (n + 1)) k :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        rw [getElem_seqPrefix, getElem_seqPrefix]
        exact apply_eq_of_seqPrefix_eq (Nat.succ_lt_succ (by simpa using hi₁)) hxy
    simp only [mem_baireClopenChain_succ_iff, h0, ih htail]

private lemma isContractiveMap_prependSingleton {A : Type*} (a : A) :
    IsContractiveMap (prependWord [a]) :=
  isContractiveMap_iff_forall_apply_congr.mpr fun x y n hxy ↦ by
    rcases n with _ | n
    · simp [prependWord_apply_of_lt]
    · have hshift (w : ℕ → A) : prependWord [a] w (n + 1) = w n := by
        rw [Nat.add_comm]; exact prependWord_apply_length_add [a] w n
      rw [hshift, hshift]
      exact apply_eq_of_seqPrefix_eq (Nat.lt_succ_self n) hxy

private lemma shift_prependWord_singleton {A : Type*} (a : A) (x : ℕ → A) :
    (fun n ↦ prependWord [a] x (n + 1)) = x :=
  funext fun n ↦ by rw [Nat.add_comm]; exact prependWord_apply_length_add [a] x n

/-- Each `baireClopenChain k` is Lipschitz reducible to `baireClopenChain (k + 1)`. -/
theorem lipschitzReducible_baireClopenChain_succ (k : ℕ) :
    LipschitzReducible (baireClopenChain k) (baireClopenChain (k + 1)) := by
  refine ⟨prependWord [0], (isContractiveMap_prependSingleton 0).isCausalMap, Set.ext fun x ↦ ?_⟩
  have h0 : prependWord [0] x 0 = 0 := by simp [prependWord_apply_of_lt]
  simp [h0, shift_prependWord_singleton]

private lemma not_lipschitzReducible_of_depends_on_prefix {X B : Set (ℕ → ℕ)} {k : ℕ}
    (hB : ∀ ⦃u v : ℕ → ℕ⦄, seqPrefix u k = seqPrefix v k → (u ∈ B ↔ v ∈ B))
    {x₀ x₁ : ℕ → ℕ} (hpref : seqPrefix x₀ k = seqPrefix x₁ k)
    (hx₀ : x₀ ∉ X) (hx₁ : x₁ ∈ X) : ¬ LipschitzReducible X B := by
  rintro ⟨f, hf, hpre⟩
  have hfx : f x₀ ∈ B ↔ f x₁ ∈ B := hB (hf k hpref)
  rw [← mem_preimage, ← mem_preimage, hpre] at hfx
  exact hx₀ (hfx.mpr hx₁)

private lemma replicate_zero_notMem_baireClopenChain_succ :
    ∀ (k : ℕ) (t : ℕ → ℕ),
      prependWord (List.replicate k 0) (prependWord [0] t) ∉ baireClopenChain (k + 1)
  | 0, t => by
    have h0 : prependWord [0] t 0 = 0 := by simp [prependWord_apply_of_lt]
    simp [h0]
  | k + 1, t => by
    have hcons : List.replicate (k + 1) 0 = [0] ++ List.replicate k 0 := rfl
    rw [hcons, prependWord_append, mem_baireClopenChain_succ_iff, shift_prependWord_singleton]
    have h0 : prependWord [0] (prependWord (List.replicate k 0) (prependWord [0] t)) 0 = 0 := by
      simp [prependWord_apply_of_lt]
    rw [h0]; simp [replicate_zero_notMem_baireClopenChain_succ k t]

private lemma replicate_zero_one_mem_baireClopenChain_succ :
    ∀ (k : ℕ) (t : ℕ → ℕ),
      prependWord (List.replicate k 0) (prependWord [1] t) ∈ baireClopenChain (k + 1)
  | 0, t => by
    have h1 : prependWord [1] t 0 = 1 := by simp [prependWord_apply_of_lt]
    simp [h1]
  | k + 1, t => by
    have hcons : List.replicate (k + 1) 0 = [0] ++ List.replicate k 0 := rfl
    rw [hcons, prependWord_append, mem_baireClopenChain_succ_iff, shift_prependWord_singleton]
    have h0 : prependWord [0] (prependWord (List.replicate k 0) (prependWord [1] t)) 0 = 0 := by
      simp [prependWord_apply_of_lt]
    rw [h0]; simp [replicate_zero_one_mem_baireClopenChain_succ k t]

/-- **Strict Ascending Clopen Chain**: `baireClopenChain k <_L baireClopenChain (k + 1)`
for every `k : ℕ`. -/
theorem lipschitzStrictLT_baireClopenChain_succ (k : ℕ) :
    LipschitzStrictLT (baireClopenChain k) (baireClopenChain (k + 1)) := by
  refine ⟨lipschitzReducible_baireClopenChain_succ k, ?_⟩
  let z0 : ℕ → ℕ := fun _ ↦ 0
  have hpref (w : ℕ → ℕ) :
      seqPrefix (prependWord (List.replicate k 0) w) k = List.replicate k 0 := by
    have hm := prependWord_mem_wordCylinder (List.replicate k 0) w
    rwa [mem_wordCylinder_iff_seqPrefix_eq, List.length_replicate] at hm
  exact not_lipschitzReducible_of_depends_on_prefix (mem_baireClopenChain_congr k)
    ((hpref _).trans (hpref _).symm)
    (replicate_zero_notMem_baireClopenChain_succ k z0)
    (replicate_zero_one_mem_baireClopenChain_succ k z0)

private lemma not_lipschitzReducible_baireClopenOmega_of_depends {B : Set (ℕ → ℕ)} {k : ℕ}
    (hB : ∀ ⦃u v : ℕ → ℕ⦄, seqPrefix u k = seqPrefix v k → (u ∈ B ↔ v ∈ B)) :
    ¬ LipschitzReducible baireClopenOmega B := by
  let x₀ : ℕ → ℕ := Function.update (fun _ ↦ k) (k + 1) 1
  let x₁ : ℕ → ℕ := Function.update (fun _ ↦ k) (k + 1) 0
  have hpref : seqPrefix x₀ k = seqPrefix x₁ k :=
    List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      rw [getElem_seqPrefix, getElem_seqPrefix]
      have hik : i < k := by simpa using hi₁
      have hi_ne : i ≠ k + 1 := by omega
      simp [x₀, x₁, Function.update_of_ne hi_ne]
  have hx₀ : x₀ ∉ baireClopenOmega := by
    have h0 : x₀ 0 = k := Function.update_of_ne (by omega) _ _
    rw [mem_baireClopenOmega_iff, h0]; simp [x₀]
  have hx₁ : x₁ ∈ baireClopenOmega := by
    have h0 : x₁ 0 = k := Function.update_of_ne (by omega) _ _
    rw [mem_baireClopenOmega_iff, h0]; simp [x₁]
  exact not_lipschitzReducible_of_depends_on_prefix hB hpref hx₀ hx₁

/-- **Strict `ω`-Bound on Baire Space**: `baireClopenChain k <_L baireClopenOmega` for every
`k : ℕ`. -/
theorem lipschitzStrictLT_baireClopenChain_omega (k : ℕ) :
    LipschitzStrictLT (baireClopenChain k) baireClopenOmega := by
  have hnot_omega_to_compl : ¬ LipschitzReducible baireClopenOmega (baireClopenChain k)ᶜ :=
    not_lipschitzReducible_baireClopenOmega_of_depends fun _ _ huv ↦
      not_congr (mem_baireClopenChain_congr k huv)
  have hnot_omega_to_k : ¬ LipschitzReducible baireClopenOmega (baireClopenChain k) :=
    not_lipschitzReducible_baireClopenOmega_of_depends (mem_baireClopenChain_congr k)
  have hle : LipschitzReducible (baireClopenChain k) baireClopenOmega :=
    ((isClopen_baireClopenChain k).lipschitzReducible_or_compl isClopen_baireClopenOmega)
      |>.resolve_right hnot_omega_to_compl
  exact ⟨hle, hnot_omega_to_k⟩

end BaireClopenHierarchy

section Witnesses

/-- On Cantor space `ℕ → Bool`, `{x | x 0 = true}` is Lipschitz self-dual. -/
theorem isLipschitzSelfDual_eval_zero_bool :
    IsLipschitzSelfDual {x : ℕ → Bool | x 0 = true} := by
  refine ⟨flipAt 0, ?_, Set.ext fun x ↦ by simp⟩
  refine isCausalMap_iff_forall_apply_congr.mpr fun x y n hxy ↦ ?_
  rcases eq_or_ne n 0 with rfl | hne
  · simp [apply_eq_of_seqPrefix_eq Nat.zero_lt_one hxy]
  · rw [flipAt_apply_of_ne hne, flipAt_apply_of_ne hne]
    exact apply_eq_of_seqPrefix_eq (Nat.lt_succ_self n) hxy

/-- On Cantor space `ℕ → Bool`, `∅` is not Wadge self-dual (`¬ WadgeReducible ∅ ∅ᶜ`). -/
theorem not_isWadgeSelfDual_empty_bool : ¬ IsWadgeSelfDual (∅ : Set (ℕ → Bool)) := by
  rintro ⟨_, _, hpre⟩
  rw [compl_empty, preimage_univ] at hpre
  exact not_nonempty_empty (hpre ▸ univ_nonempty)

end Witnesses

end MartinMonkAndHierarchy

end Descriptive
