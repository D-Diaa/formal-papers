module

public import PaperLib.RepresentationTheory.PositiveDefinite.ProductTrace

import PaperLib.RepresentationTheory.PositiveDefinite.NormalRestriction

/-!
# Character Factorization on Binary and Finite Indexed Direct Product Groups

This module completes the classification of extremal Thoma group characters on binary direct
products $\Gamma_1 \times \Gamma_2$ and finite indexed direct products
$\prod_{i \in \iota} \Gamma_i$, establishing that every Thoma character factors uniquely as the
tensor product of its coordinate marginal characters, constructing the canonical product
equivalences $\mathrm{Char}(\Gamma_1) \times \mathrm{Char}(\Gamma_2) \simeq
\mathrm{Char}(\Gamma_1 \times \Gamma_2)$ and
$(\forall i : \iota,\; \mathrm{Char}(\Gamma_i)) \simeq
\mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$, and deducing the corresponding factorization
characterizations along surjective homomorphisms out of direct products.

## Main declarations

* `Group.eq_prodPosType_of_isGroupCharacter`, `Group.isGroupCharacter_prod_iff`,
  `Group.isGroupCharacter_prod_iff_exists`: complete marginal tensor-product characterization of
  $\mathrm{Char}(\Gamma_1 \times \Gamma_2)$.
* `Group.groupCharacterSetProdEquiv`, `Group.isGroupCharacter_of_surjective_prod_iff`: canonical
  equivalence $\mathrm{Char}(\Gamma_1) \times \mathrm{Char}(\Gamma_2) \simeq
  \mathrm{Char}(\Gamma_1 \times \Gamma_2)$ and surjective homomorphism pullback factorization.
* `Group.piPosType`, `Group.piMarginal`, `Group.isPositiveType_piPosType`,
  `Group.isGroupTrace_piPosType`, `Group.isGroupCharacter_piMarginal`: finite indexed tensor-product
  functions $\Phi(g) = \prod_{i \in \iota} \varphi_i(g_i)$ and coordinate marginals.
* `Group.isGroupCharacter_piPosType`, `Group.eq_piPosType_of_isGroupCharacter`,
  `Group.isGroupCharacter_pi_iff`, `Group.groupCharacterSetPiEquiv`,
  `Group.isGroupCharacter_of_surjective_pi_iff`: complete Thoma character factorization and
  canonical equivalence on finite indexed direct product groups $\prod_{i \in \iota} \Gamma_i$.
-/

@[expose] public section

namespace Group

section BinaryProductCharacters

variable {Γ₁ Γ₂ Γ : Type*} [Group Γ₁] [Group Γ₂] [Group Γ]

/-- Every Thoma character $\varphi \in \mathrm{Char}(\Gamma_1 \times \Gamma_2)$ factors as the
tensor product of its two coordinate marginals. -/
theorem eq_prodPosType_of_isGroupCharacter {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsGroupCharacter φ) :
    φ = Group.prodPosType (fun γ₁ ↦ φ (γ₁, 1)) (fun γ₂ ↦ φ (1, γ₂)) :=
  hφ.isGroupTrace.eq_prodPosType_of_isGroupCharacter_fst hφ.fst_marginal

/-- **Binary direct-product Thoma character factorization**: a function
$\varphi : \Gamma_1 \times \Gamma_2 \to \mathbb{C}$ belongs to
$\mathrm{Char}(\Gamma_1 \times \Gamma_2)$ if and only if its marginals belong to
$\mathrm{Char}(\Gamma_1)$ and $\mathrm{Char}(\Gamma_2)$ and $\varphi$ is their tensor product. -/
theorem isGroupCharacter_prod_iff {φ : Γ₁ × Γ₂ → ℂ} :
    IsGroupCharacter φ ↔
      IsGroupCharacter (fun γ₁ ↦ φ (γ₁, 1)) ∧
        IsGroupCharacter (fun γ₂ ↦ φ (1, γ₂)) ∧
        φ = prodPosType (fun γ₁ ↦ φ (γ₁, 1)) (fun γ₂ ↦ φ (1, γ₂)) :=
  ⟨fun hφ ↦ ⟨hφ.fst_marginal, hφ.snd_marginal, eq_prodPosType_of_isGroupCharacter hφ⟩,
    fun ⟨h₁, h₂, h_eq⟩ ↦ h_eq ▸ h₁.prodPosType h₂⟩

/-- Existential form of binary direct-product Thoma character factorization. -/
theorem isGroupCharacter_prod_iff_exists {φ : Γ₁ × Γ₂ → ℂ} :
    IsGroupCharacter φ ↔
      ∃ (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ),
        IsGroupCharacter φ₁ ∧ IsGroupCharacter φ₂ ∧ φ = prodPosType φ₁ φ₂ := by
  refine ⟨fun hφ ↦
    ⟨_, _, hφ.fst_marginal, hφ.snd_marginal, eq_prodPosType_of_isGroupCharacter hφ⟩, ?_⟩
  rintro ⟨φ₁, φ₂, h₁, h₂, rfl⟩
  exact h₁.prodPosType h₂

variable (Γ₁ Γ₂) in
/-- Canonical bijection $\mathrm{Char}(\Gamma_1) \times \mathrm{Char}(\Gamma_2) \simeq
\mathrm{Char}(\Gamma_1 \times \Gamma_2)$ sending $(\varphi_1, \varphi_2)$ to
$\varphi_1 \otimes \varphi_2$ and inverting via coordinate marginals. -/
noncomputable def groupCharacterSetProdEquiv :
    groupCharacterSet Γ₁ × groupCharacterSet Γ₂ ≃ groupCharacterSet (Γ₁ × Γ₂) where
  toFun p := ⟨prodPosType p.1.1 p.2.1,
    mem_groupCharacterSet_iff.mpr
      ((mem_groupCharacterSet_iff.mp p.1.2).prodPosType (mem_groupCharacterSet_iff.mp p.2.2))⟩
  invFun φ :=
    (⟨fun γ₁ ↦ φ.1 (γ₁, 1), by exact fst_marginal_mem_groupCharacterSet φ.2⟩,
     ⟨fun γ₂ ↦ φ.1 (1, γ₂), by exact snd_marginal_mem_groupCharacterSet φ.2⟩)
  left_inv p := Prod.ext
    (Subtype.ext <| funext <|
      prodPosType_inl_of_one p.1.1 (mem_groupCharacterSet_iff.mp p.2.2).isGroupTrace.map_one)
    (Subtype.ext <| funext <|
      prodPosType_inr_of_one p.2.1 (mem_groupCharacterSet_iff.mp p.1.2).isGroupTrace.map_one)
  right_inv φ :=
    Subtype.ext (eq_prodPosType_of_isGroupCharacter (mem_groupCharacterSet_iff.mp φ.2)).symm

/-- Definitional unfolding of the forward map of `Group.groupCharacterSetProdEquiv`. -/
lemma groupCharacterSetProdEquiv_def (p : groupCharacterSet Γ₁ × groupCharacterSet Γ₂) :
    (groupCharacterSetProdEquiv Γ₁ Γ₂ p).1 = prodPosType p.1.1 p.2.1 :=
  rfl

@[simp, grind =]
lemma groupCharacterSetProdEquiv_apply (p : groupCharacterSet Γ₁ × groupCharacterSet Γ₂)
    (g : Γ₁ × Γ₂) :
    (groupCharacterSetProdEquiv Γ₁ Γ₂ p).1 g = p.1.1 g.1 * p.2.1 g.2 :=
  rfl

@[simp, grind =]
lemma groupCharacterSetProdEquiv_symm_fst_apply (φ : groupCharacterSet (Γ₁ × Γ₂)) (γ₁ : Γ₁) :
    ((groupCharacterSetProdEquiv Γ₁ Γ₂).symm φ).1.1 γ₁ = φ.1 (γ₁, 1) :=
  rfl

@[simp, grind =]
lemma groupCharacterSetProdEquiv_symm_snd_apply (φ : groupCharacterSet (Γ₁ × Γ₂)) (γ₂ : Γ₂) :
    ((groupCharacterSetProdEquiv Γ₁ Γ₂).symm φ).2.1 γ₂ = φ.1 (1, γ₂) :=
  rfl

/-- Along any surjective group homomorphism $p : \Gamma_1 \times \Gamma_2 \to^* \Gamma$, a function
$\psi : \Gamma \to \mathbb{C}$ lies in $\mathrm{Char}(\Gamma)$ if and only if $\psi \circ p$ factors
as $\varphi_1 \otimes \varphi_2$ for some $\varphi_i \in \mathrm{Char}(\Gamma_i)$. -/
theorem isGroupCharacter_of_surjective_prod_iff {p : Γ₁ × Γ₂ →* Γ} (hp : Function.Surjective p)
    {ψ : Γ → ℂ} :
    IsGroupCharacter ψ ↔
      ∃ (φ₁ : Γ₁ → ℂ) (φ₂ : Γ₂ → ℂ),
        IsGroupCharacter φ₁ ∧ IsGroupCharacter φ₂ ∧
          ∀ (x : Γ₁) (y : Γ₂), ψ (p (x, y)) = φ₁ x * φ₂ y := by
  rw [← isGroupCharacter_comp_iff hp, isGroupCharacter_prod_iff_exists]
  refine exists_congr fun φ₁ ↦ exists_congr fun φ₂ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · exact congrFun h (x, y)
  · ext ⟨x, y⟩
    exact h x y

end BinaryProductCharacters

section IndexedProductCharacters

/-- Finite indexed tensor-product function $\Phi(g) = \prod_{i \in \iota} \varphi_i(g_i)$ on the
direct product $\prod_{i \in \iota} \Gamma_i$. -/
def piPosType {ι : Type*} [Fintype ι] {Γ : ι → Type*} (φ : ∀ i : ι, Γ i → ℂ)
    (g : ∀ i : ι, Γ i) : ℂ :=
  ∏ i : ι, φ i (g i)

/-- Definitional unfolding of `Group.piPosType`. -/
lemma piPosType_def {ι : Type*} [Fintype ι] {Γ : ι → Type*} (φ : ∀ i : ι, Γ i → ℂ) :
    piPosType φ = fun g ↦ ∏ i : ι, φ i (g i) :=
  rfl

@[simp, grind =]
lemma piPosType_apply {ι : Type*} [Fintype ι] {Γ : ι → Type*} (φ : ∀ i : ι, Γ i → ℂ)
    (g : ∀ i : ι, Γ i) :
    piPosType φ g = ∏ i : ι, φ i (g i) :=
  rfl

/-- If $\varphi_i(1) = 1$ for every $i \in \iota$, then `Group.piPosType φ 1 = 1`. -/
lemma piPosType_one_of_one {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, One (Γ i)]
    {φ : ∀ i : ι, Γ i → ℂ} (h1 : ∀ i : ι, φ i 1 = 1) :
    piPosType φ 1 = 1 :=
  Finset.prod_eq_one fun i _ ↦ h1 i

/-- Coordinate marginal $x \mapsto \Phi(\mathrm{mulSingle}(i, x))$ of a function
$\Phi : (\prod_{j \in \iota} \Gamma_j) \to \mathbb{C}$ on an indexed direct product. -/
noncomputable def piMarginal {ι : Type*} {Γ : ι → Type*} [∀ i, One (Γ i)]
    (Φ : (∀ i : ι, Γ i) → ℂ) (i : ι) (x : Γ i) : ℂ := by
  classical
  exact Φ (Pi.mulSingle i x)

/-- Definitional unfolding of `Group.piMarginal` with classical index decidability. -/
lemma piMarginal_def {ι : Type*} {Γ : ι → Type*} [∀ i, One (Γ i)]
    (Φ : (∀ i : ι, Γ i) → ℂ) (i : ι) (x : Γ i) :
    piMarginal Φ i x = (by classical exact Φ (Pi.mulSingle i x)) :=
  rfl

/-- Evaluation of `Group.piMarginal` via `Pi.mulSingle` given `[DecidableEq ι]`. -/
lemma piMarginal_eq_mulSingle {ι : Type*} [DecidableEq ι] {Γ : ι → Type*} [∀ i, One (Γ i)]
    (Φ : (∀ i : ι, Γ i) → ℂ) (i : ι) (x : Γ i) :
    piMarginal Φ i x = Φ (Pi.mulSingle i x) := by
  classical
  rw [piMarginal_def]
  congr 1
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp, grind =]
lemma piMarginal_one {ι : Type*} {Γ : ι → Type*} [∀ i, One (Γ i)]
    (Φ : (∀ i : ι, Γ i) → ℂ) (i : ι) :
    piMarginal Φ i 1 = Φ 1 := by
  classical
  simp [piMarginal_def]

/-- When every factor $\varphi_j$ satisfies $\varphi_j(1) = 1$, the $i$-th coordinate marginal of
`Group.piPosType φ` recovers $\varphi_i$. -/
@[simp, grind =]
lemma piMarginal_piPosType_of_one {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, One (Γ i)]
    {φ : ∀ i : ι, Γ i → ℂ} (h1 : ∀ j : ι, φ j 1 = 1) (i : ι) :
    piMarginal (piPosType φ) i = φ i := by
  classical
  ext x
  rw [piMarginal_eq_mulSingle, piPosType_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.mulSingle_eq_of_ne hji, h1 j]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- If each $\varphi_i : \Gamma_i \to \mathbb{C}$ is of positive type on $\Gamma_i$, then
`Group.piPosType φ` is of positive type on $\prod_{i \in \iota} \Gamma_i$. -/
theorem isPositiveType_piPosType {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {φ : ∀ i : ι, Γ i → ℂ} (hφ : ∀ i : ι, IsPositiveType (φ i)) :
    IsPositiveType (Group.piPosType φ) := by
  classical
  suffices h_fin : ∀ s : Finset ι, IsPositiveType (fun g : ∀ i : ι, Γ i ↦ ∏ i ∈ s, φ i (g i)) from
    h_fin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using IsPositiveType.const_one
  | insert a s ha ih =>
    have h_eq : (fun g : ∀ i : ι, Γ i ↦ ∏ i ∈ insert a s, φ i (g i)) =
        (φ a ∘ Pi.evalMonoidHom Γ a) * (fun g ↦ ∏ i ∈ s, φ i (g i)) := by
      ext g
      simp [Finset.prod_insert ha]
    rw [h_eq]
    exact ((hφ a).comp_monoidHom (Pi.evalMonoidHom Γ a)).mul ih

/-- If each $\varphi_i \in \mathrm{Tr}(\Gamma_i)$, then
`Group.piPosType φ` belongs to $\mathrm{Tr}(\prod_{i \in \iota} \Gamma_i)$. -/
theorem isGroupTrace_piPosType {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {φ : ∀ i : ι, Γ i → ℂ} (hφ : ∀ i : ι, IsGroupTrace (φ i)) :
    IsGroupTrace (Group.piPosType φ) := by
  refine isGroupTrace_iff.mpr ⟨isPositiveType_piPosType (fun i ↦ (hφ i).isPositiveType),
    piPosType_one_of_one (fun i ↦ (hφ i).map_one), fun g h ↦ ?_⟩
  simp only [piPosType_apply, Pi.mul_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (hφ i).map_mul_comm (g i) (h i)

private def piMulSingleHom {ι : Type*} [DecidableEq ι] (Γ : ι → Type*) [∀ i, Monoid (Γ i)]
    (i : ι) : Γ i →* ∀ j : ι, Γ j where
  toFun := Pi.mulSingle i
  map_one' := Pi.mulSingle_one i
  map_mul' x y := Pi.mulSingle_mul i x y

/-- Every coordinate marginal `Group.piMarginal Φ i` of a group trace
$\Phi \in \mathrm{Tr}(\prod_{j \in \iota} \Gamma_j)$ belongs to $\mathrm{Tr}(\Gamma_i)$. -/
theorem isGroupTrace_piMarginal {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {Φ : (∀ i : ι, Γ i) → ℂ} (hΦ : IsGroupTrace Φ) (i : ι) :
    IsGroupTrace (Group.piMarginal Φ i) := by
  classical
  have h_eq : Group.piMarginal Φ i = Φ ∘ piMulSingleHom Γ i :=
    funext fun x ↦ piMarginal_eq_mulSingle Φ i x
  rw [h_eq]
  exact hΦ.comp_monoidHom (piMulSingleHom Γ i)

/-- Every coordinate marginal `Group.piMarginal Φ i` of a Thoma character
$\Phi \in \mathrm{Char}(\prod_{j \in \iota} \Gamma_j)$ belongs to $\mathrm{Char}(\Gamma_i)$. -/
theorem isGroupCharacter_piMarginal {ι : Type*} {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {Φ : (∀ i : ι, Γ i) → ℂ} (hΦ : IsGroupCharacter Φ) (i : ι) :
    IsGroupCharacter (Group.piMarginal Φ i) := by
  classical
  have h_eq : Group.piMarginal Φ i = Φ ∘ piMulSingleHom Γ i :=
    funext fun x ↦ piMarginal_eq_mulSingle Φ i x
  rw [h_eq, isGroupCharacter_iff]
  refine hΦ.comp_monoidHom_of_intertwined (piMulSingleHom Γ i)
    (fun h ↦ Pi.mulSingle i (ConjAct.ofConjAct h))
    (fun g ↦ ConjAct.toConjAct (g i)) (fun h x ↦ ?_) (fun g x ↦ ?_)
  · change Pi.mulSingle i (ConjAct.ofConjAct h * x * (ConjAct.ofConjAct h)⁻¹) =
      Pi.mulSingle i (ConjAct.ofConjAct h) * Pi.mulSingle i x *
        (Pi.mulSingle i (ConjAct.ofConjAct h))⁻¹
    rw [← Pi.mulSingle_inv, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul]
  · ext j
    change g j * Pi.mulSingle i x j * (g j)⁻¹ =
      Pi.mulSingle i (g i * x * (g i)⁻¹) j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private def piCoordReplaceHom {ι : Type*} [DecidableEq ι] (Γ : ι → Type*) [∀ i, Group (Γ i)]
    (a : ι) : Γ a × (∀ i : ι, Γ i) →* (∀ i : ι, Γ i) where
  toFun p i := if h : i = a then h ▸ p.1 else p.2 i
  map_one' := by
    ext i
    split_ifs with h
    · subst h; rfl
    · rfl
  map_mul' p q := by
    ext i
    change (if h : i = a then h ▸ (p.1 * q.1) else p.2 i * q.2 i) =
      (if h : i = a then h ▸ p.1 else p.2 i) * (if h : i = a then h ▸ q.1 else q.2 i)
    split_ifs with h
    · subst h; rfl
    · rfl

private lemma piCoordReplaceHom_apply_self {ι : Type*} [DecidableEq ι] (Γ : ι → Type*)
    [∀ i, Group (Γ i)] (a : ι) (x : Γ a) (g : ∀ i : ι, Γ i) :
    piCoordReplaceHom Γ a (x, g) a = x := by
  change (if h : a = a then h ▸ x else g a) = x
  simp

private lemma piCoordReplaceHom_apply_of_ne {ι : Type*} [DecidableEq ι] (Γ : ι → Type*)
    [∀ i, Group (Γ i)] (a : ι) (x : Γ a) (g : ∀ i : ι, Γ i) {i : ι} (hne : i ≠ a) :
    piCoordReplaceHom Γ a (x, g) i = g i := by
  change (if h : i = a then h ▸ x else g i) = g i
  simp [hne]

private lemma piCoordReplaceHom_surjective {ι : Type*} [DecidableEq ι] (Γ : ι → Type*)
    [∀ i, Group (Γ i)] (a : ι) :
    Function.Surjective (piCoordReplaceHom Γ a) := fun g ↦
  ⟨(g a, g), funext fun i ↦ by
    by_cases h : i = a
    · subst h; exact piCoordReplaceHom_apply_self Γ i (g i) g
    · exact piCoordReplaceHom_apply_of_ne Γ a (g a) g h⟩

/-- If each $\varphi_i \in \mathrm{Char}(\Gamma_i)$ on a finite index type $\iota$, then
`Group.piPosType φ` belongs to $\mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$. -/
theorem isGroupCharacter_piPosType {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {φ : ∀ i : ι, Γ i → ℂ} (hφ : ∀ i : ι, IsGroupCharacter (φ i)) :
    IsGroupCharacter (Group.piPosType φ) := by
  classical
  suffices h_fin : ∀ s : Finset ι, IsGroupCharacter (fun g : ∀ i : ι, Γ i ↦ ∏ i ∈ s, φ i (g i)) from
    h_fin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using isGroupCharacter_const_one
  | insert a s ha ih =>
    refine (isGroupCharacter_comp_iff (piCoordReplaceHom_surjective Γ a)).mp ?_
    have h_comp :
        ((fun g : ∀ i : ι, Γ i ↦ ∏ i ∈ insert a s, φ i (g i)) ∘ piCoordReplaceHom Γ a) =
          Group.prodPosType (φ a) (fun g : ∀ i : ι, Γ i ↦ ∏ i ∈ s, φ i (g i)) := by
      ext ⟨x, g⟩
      simp only [Function.comp_apply, Finset.prod_insert ha, Group.prodPosType_mk,
        piCoordReplaceHom_apply_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [piCoordReplaceHom_apply_of_ne Γ a x g (fun hia ↦ ha (hia ▸ hi))]
    rw [h_comp]
    exact (hφ a).prodPosType ih

/-- Every Thoma character $\Phi \in \mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$ on a finite
indexed direct product factors as `Group.piPosType (Group.piMarginal Φ)`. -/
theorem eq_piPosType_of_isGroupCharacter {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {Φ : (∀ i : ι, Γ i) → ℂ} (hΦ : IsGroupCharacter Φ) :
    Φ = Group.piPosType (Group.piMarginal Φ) := by
  classical
  have h_fin : ∀ (s : Finset ι) (g : ∀ i : ι, Γ i),
      Φ (fun i ↦ if i ∈ s then g i else 1) = ∏ i ∈ s, Group.piMarginal Φ i (g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty]
      exact hΦ.isGroupTrace.map_one
    | insert a s ha ih =>
      intro g
      have h_pull : IsGroupCharacter (Φ ∘ piCoordReplaceHom Γ a) :=
        (isGroupCharacter_comp_iff (piCoordReplaceHom_surjective Γ a)).mpr hΦ
      let h_rest : ∀ i : ι, Γ i := fun i ↦ if i ∈ s then g i else 1
      have h_step := congrFun (eq_prodPosType_of_isGroupCharacter h_pull) (g a, h_rest)
      simp only [Function.comp_apply, Group.prodPosType_mk] at h_step
      have h_lhs : piCoordReplaceHom Γ a (g a, h_rest) =
          fun i ↦ if i ∈ insert a s then g i else 1 := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [piCoordReplaceHom_apply_self]
        · simp [piCoordReplaceHom_apply_of_ne Γ a (g a) h_rest hia, hia, h_rest]
      have h_m1 : piCoordReplaceHom Γ a (g a, 1) = Pi.mulSingle a (g a) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [piCoordReplaceHom_apply_self]
        · simp [piCoordReplaceHom_apply_of_ne Γ a (g a) 1 hia, hia]
      have h_m2 : piCoordReplaceHom Γ a (1, h_rest) = h_rest := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [piCoordReplaceHom_apply_self, h_rest, ha]
        · simp [piCoordReplaceHom_apply_of_ne Γ a 1 h_rest hia]
      rw [Finset.prod_insert ha]
      rw [h_lhs, h_m1, h_m2, ← piMarginal_eq_mulSingle Φ a (g a), ih g] at h_step
      exact h_step
  ext g
  simpa only [Finset.mem_univ, ↓reduceIte, piPosType_apply] using h_fin Finset.univ g

/-- **Finite indexed direct-product Thoma character factorization**: on any finite family of groups
$(\Gamma_i)_{i \in \iota}$, a function $\Phi : (\prod_{i \in \iota} \Gamma_i) \to \mathbb{C}$ lies
in $\mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$ if and only if there exist
$\varphi_i \in \mathrm{Char}(\Gamma_i)$ ($i \in \iota$) such that
$\Phi(g) = \prod_{i \in \iota} \varphi_i(g_i)$ for all $g$. -/
theorem isGroupCharacter_pi_iff {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {Φ : (∀ i : ι, Γ i) → ℂ} :
    IsGroupCharacter Φ ↔
      ∃ φ : ∀ i : ι, Γ i → ℂ,
        (∀ i : ι, IsGroupCharacter (φ i)) ∧ ∀ g : ∀ i : ι, Γ i, Φ g = ∏ i : ι, φ i (g i) := by
  refine ⟨fun hΦ ↦
    ⟨piMarginal Φ, isGroupCharacter_piMarginal hΦ,
      fun g ↦ congrFun (eq_piPosType_of_isGroupCharacter hΦ) g⟩, ?_⟩
  rintro ⟨φ, hφ, h_eq⟩
  have hΦ_eq : Φ = piPosType φ := funext h_eq
  exact hΦ_eq ▸ isGroupCharacter_piPosType hφ

/-- Marginal characterization of $\mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$ via
`Group.piMarginal` and `Group.piPosType`. -/
theorem isGroupCharacter_pi_iff_piMarginal {ι : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, Group (Γ i)] {Φ : (∀ i : ι, Γ i) → ℂ} :
    IsGroupCharacter Φ ↔
      (∀ i : ι, IsGroupCharacter (piMarginal Φ i)) ∧ Φ = piPosType (piMarginal Φ) :=
  ⟨fun hΦ ↦ ⟨isGroupCharacter_piMarginal hΦ, eq_piPosType_of_isGroupCharacter hΦ⟩,
    fun ⟨hm, h_eq⟩ ↦ h_eq ▸ isGroupCharacter_piPosType hm⟩

/-- Canonical bijection $(\forall i : \iota,\; \mathrm{Char}(\Gamma_i)) \simeq
\mathrm{Char}(\prod_{i \in \iota} \Gamma_i)$ for any finite index type $\iota$. -/
noncomputable def groupCharacterSetPiEquiv {ι : Type*} [Fintype ι] (Γ : ι → Type*)
    [∀ i, Group (Γ i)] :
    (∀ i : ι, groupCharacterSet (Γ i)) ≃ groupCharacterSet (∀ i : ι, Γ i) where
  toFun φ := ⟨piPosType (fun i ↦ (φ i).1),
    mem_groupCharacterSet_iff.mpr
      (isGroupCharacter_piPosType fun i ↦ mem_groupCharacterSet_iff.mp (φ i).2)⟩
  invFun Φ := fun i ↦ ⟨piMarginal Φ.1 i,
    mem_groupCharacterSet_iff.mpr
      (isGroupCharacter_piMarginal (mem_groupCharacterSet_iff.mp Φ.2) i)⟩
  left_inv φ := funext fun i ↦ Subtype.ext <|
    piMarginal_piPosType_of_one
      (fun j ↦ (mem_groupCharacterSet_iff.mp (φ j).2).isGroupTrace.map_one) i
  right_inv Φ :=
    Subtype.ext (eq_piPosType_of_isGroupCharacter (mem_groupCharacterSet_iff.mp Φ.2)).symm

/-- Definitional unfolding of `Group.groupCharacterSetPiEquiv`. -/
lemma groupCharacterSetPiEquiv_def {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    (φ : ∀ i : ι, groupCharacterSet (Γ i)) :
    (groupCharacterSetPiEquiv Γ φ).1 = piPosType (fun i ↦ (φ i).1) :=
  rfl

@[simp, grind =]
lemma groupCharacterSetPiEquiv_apply {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    (φ : ∀ i : ι, groupCharacterSet (Γ i)) (g : ∀ i : ι, Γ i) :
    (groupCharacterSetPiEquiv Γ φ).1 g = ∏ i : ι, (φ i).1 (g i) :=
  rfl

@[simp, grind =]
lemma groupCharacterSetPiEquiv_symm_apply {ι : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, Group (Γ i)] (Φ : groupCharacterSet (∀ i : ι, Γ i)) (i : ι) :
    ((groupCharacterSetPiEquiv Γ).symm Φ i).1 = piMarginal Φ.1 i :=
  rfl

/-- Along any surjective group homomorphism $p : (\prod_{i \in \iota} \Gamma_i) \to^* \Lambda$ out
of a finite indexed direct product, $\psi : \Lambda \to \mathbb{C}$ belongs to
$\mathrm{Char}(\Lambda)$ if and only if $\psi(p(g)) = \prod_{i \in \iota} \varphi_i(g_i)$ for some
family $\varphi_i \in \mathrm{Char}(\Gamma_i)$. -/
theorem isGroupCharacter_of_surjective_pi_iff {ι Λ : Type*} [Fintype ι] {Γ : ι → Type*}
    [∀ i, Group (Γ i)] [Group Λ] {p : (∀ i : ι, Γ i) →* Λ} (hp : Function.Surjective p)
    {ψ : Λ → ℂ} :
    IsGroupCharacter ψ ↔
      ∃ φ : ∀ i : ι, Γ i → ℂ,
        (∀ i : ι, IsGroupCharacter (φ i)) ∧
          ∀ g : ∀ i : ι, Γ i, ψ (p g) = ∏ i : ι, φ i (g i) := by
  rw [← isGroupCharacter_comp_iff hp, isGroupCharacter_pi_iff]
  rfl

end IndexedProductCharacters

end Group
