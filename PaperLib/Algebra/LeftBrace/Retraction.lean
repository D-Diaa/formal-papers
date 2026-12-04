module

public import PaperLib.Algebra.LeftBrace.CycleSet

/-!
# Retraction Congruence, Simple Cycle Sets, and Explicit Models

This module formalizes the Etingof--Schedler--Soloviev retraction equivalence relation and
retracted quotient cycle sets (`YangBaxter.CycleSet.retractSetoid`, `YangBaxter.CycleSet.Ret`),
permutation groups and indecomposable and simple cycle sets (`YangBaxter.CycleSet.permGroup`,
`YangBaxter.CycleSet.IsIndecomposable`, `YangBaxter.CycleSet.IsSimple`), the congruence
characterization of simplicity (`YangBaxter.CycleSet.isSimple_iff_congruence`), cyclic shift cycle
sets on $\mathbb{Z}/n\mathbb{Z}$ (`YangBaxter.CycleSet.zmod`), Rump's four-element non-simple
indecomposable cycle set and its explicit retraction onto $\mathbb{Z}/2\mathbb{Z}$
(`YangBaxter.CycleSet.rumpFour`, `YangBaxter.CycleSet.retRumpFourEquivZModTwo`), and nontrivial
separation witnesses.

## Main declarations

- `YangBaxter.CycleSet.retractSetoid`, `YangBaxter.CycleSet.Ret`, `YangBaxter.CycleSet.retMk`,
  `YangBaxter.CycleSet.retHom`: the Etingof--Schedler--Soloviev retraction congruence, quotient
  cycle set $\mathrm{Ret}(X)$, canonical projection, and retraction epimorphism.
- `YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate`,
  `YangBaxter.CycleSet.instIsCongruenceRetractOfFinite`, `YangBaxter.CycleSet.instCycleSetRet`,
  `YangBaxter.CycleSet.instIsNondegenerateRet`: unified congruence, quotient cycle set, and
  non-degeneracy instances on $\mathrm{Ret}(X)$.
- `YangBaxter.CycleSet.permGroup`, `YangBaxter.CycleSet.IsIndecomposable`,
  `YangBaxter.CycleSet.IsSimple`, `YangBaxter.CycleSet.isSimple_iff_congruence`,
  `YangBaxter.CycleSet.isSimple_of_natCard_eq_two`: permutation group $\mathcal{G}(X)$,
  indecomposability, simplicity, congruence criterion, and simplicity of two-element cycle sets.
- `YangBaxter.CycleSet.zmod`, `YangBaxter.CycleSet.rumpFour`,
  `YangBaxter.CycleSet.retRumpFourEquivZModTwo`: cyclic shift cycle sets on `ZMod n`, Rump's
  four-element cycle set on `Fin 4`, and the isomorphism
  $\mathrm{Ret}(\mathrm{Fin}\,4) \simeq \mathrm{ZMod}\,2$.
- `YangBaxter.CycleSet.exists_nontrivial_isIndecomposable`,
  `YangBaxter.CycleSet.exists_nontrivial_not_isIndecomposable`,
  `YangBaxter.CycleSet.exists_nontrivial_isSimple`,
  `YangBaxter.CycleSet.exists_nontrivial_not_isSimple`: nontrivial separation witnesses.

## Source correspondence

- `subsec:leftbrace-ybe-cycleset`: retraction congruence, retracted cycle sets, permutation groups,
  indecomposability, simplicity, cyclic shift models, and Rump's four-element cycle set.
- `def:ybe-retraction-congruence`: `YangBaxter.CycleSet.retractSetoid`,
  `YangBaxter.CycleSet.retractSetoid_def`, `YangBaxter.CycleSet.retractSetoid_rel`.
- `prop:ybe-retraction-quotient`: `YangBaxter.CycleSet.retractSetoid_eq_ybeRetractSetoid`,
  `YangBaxter.CycleSet.retractSetoid_sigma`,
  `YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate`,
  `YangBaxter.CycleSet.instIsCongruenceRetractOfFinite`, `YangBaxter.CycleSet.Ret`,
  `YangBaxter.CycleSet.instFiniteRet`, `YangBaxter.CycleSet.instCycleSetRet`,
  `YangBaxter.CycleSet.retMk`, `YangBaxter.CycleSet.sigma_retMk`,
  `YangBaxter.CycleSet.sigma_symm_retMk`, `YangBaxter.CycleSet.sqMap_retMk`,
  `YangBaxter.CycleSet.retHom`, `YangBaxter.CycleSet.isEpimorphism_retHom`,
  `YangBaxter.CycleSet.ker_retHom`, `YangBaxter.CycleSet.toYBE_retMk`,
  `YangBaxter.CycleSet.instIsNondegenerateRet`.
- `def:ybe-simple-cycleset`: `YangBaxter.CycleSet.permGroup`,
  `YangBaxter.CycleSet.sigma_mem_permGroup`, `YangBaxter.CycleSet.IsIndecomposable`,
  `YangBaxter.CycleSet.IsIndecomposable.of_surjective`, `YangBaxter.CycleSet.IsIndecomposable.ret`,
  `YangBaxter.CycleSet.isIndecomposable_congr`, `YangBaxter.CycleSet.IsSimple`,
  `YangBaxter.CycleSet.zmod`, `YangBaxter.CycleSet.isNondegenerate_zmod`,
  `YangBaxter.CycleSet.rumpFourSigma`, `YangBaxter.CycleSet.rumpFour`.
- `prop:ybe-simple-congruence`: `YangBaxter.CycleSet.subsingleton_or_bijective_of_congruence`,
  `YangBaxter.CycleSet.IsSimple.of_congruence`,
  `YangBaxter.CycleSet.IsSimple.eq_bot_or_eq_top_of_isCongruence`,
  `YangBaxter.CycleSet.isSimple_iff_congruence`, `YangBaxter.CycleSet.IsSimple.of_equiv`,
  `YangBaxter.CycleSet.isSimple_congr`, `YangBaxter.CycleSet.isSimple_of_natCard_eq_two`,
  `YangBaxter.CycleSet.not_isSimple_trivial_zmod_three`,
  `YangBaxter.CycleSet.not_isIndecomposable_trivial`, `YangBaxter.CycleSet.isSimple_zmod_two`,
  `YangBaxter.CycleSet.isIndecomposable_zmod_two`, `YangBaxter.CycleSet.rumpFourSigma_zero_ne_one`,
  `YangBaxter.CycleSet.isNondegenerate_rumpFour`, `YangBaxter.CycleSet.isIndecomposable_rumpFour`,
  `YangBaxter.CycleSet.toYBE_rumpFour_ne_swap`, `YangBaxter.CycleSet.rumpFourSigma_eq_iff_parity`,
  `YangBaxter.CycleSet.retractSetoid_rumpFour_ne_bot`,
  `YangBaxter.CycleSet.retractSetoid_rumpFour_ne_top`, `YangBaxter.CycleSet.not_isSimple_rumpFour`,
  `YangBaxter.CycleSet.not_bijective_retHom_rumpFour`,
  `YangBaxter.CycleSet.retRumpFourEquivZModTwo`, `YangBaxter.CycleSet.isSimple_ret_rumpFour`,
  `YangBaxter.CycleSet.exists_nontrivial_isIndecomposable`,
  `YangBaxter.CycleSet.exists_nontrivial_not_isIndecomposable`,
  `YangBaxter.CycleSet.exists_nontrivial_isSimple`,
  `YangBaxter.CycleSet.exists_nontrivial_not_isSimple`.
-/

@[expose] public section

namespace YangBaxter.CycleSet

section RetractionCongruence

variable {X : Type*} [CycleSet X]

variable (X) in
/-- The Etingof--Schedler--Soloviev retract equivalence relation $\sim_\sigma$ on a cycle set $X$,
defined by $x \sim_\sigma y \iff \sigma_x = \sigma_y$. -/
def retractSetoid : Setoid X := Setoid.ker (sigma : X → Equiv.Perm X)

/-- Definitional equality for `YangBaxter.CycleSet.retractSetoid`. -/
lemma retractSetoid_def : retractSetoid X = Setoid.ker (sigma : X → Equiv.Perm X) := rfl

/-- Two elements of $X$ are related by `retractSetoid X` iff their left multiplications agree. -/
@[simp, grind =] lemma retractSetoid_rel (x y : X) : retractSetoid X x y ↔ sigma x = sigma y :=
  Iff.rfl

/-- The retract relation of a cycle set $X$ coincides with the Yang--Baxter retract relation of
`YangBaxter.CycleSet.toYBE`. -/
theorem retractSetoid_eq_ybeRetractSetoid : retractSetoid X = ybeRetractSetoid (toYBE X) := by
  ext x y
  simp only [retractSetoid_rel, ybeRetractSetoid_rel]
  refine ⟨fun h ↦ funext fun z ↦ by rw [ybeLeft_toYBE, ybeLeft_toYBE, h],
    fun h ↦ Equiv.ext fun z ↦ ?_⟩
  have hz := congr_fun h (sigma x z)
  rw [ybeLeft_toYBE, ybeLeft_toYBE, Equiv.symm_apply_apply] at hz
  rw [← (sigma y).apply_symm_apply (sigma x z), ← hz]

/-- On any cycle set $X$, $x \sim_\sigma y$ and $x' \sim_\sigma y'$ imply
$x \cdot x' \sim_\sigma y \cdot y'$. -/
theorem retractSetoid_sigma {x y x' y' : X}
    (hxy : retractSetoid X x y) (hx'y' : retractSetoid X x' y') :
    retractSetoid X (sigma x x') (sigma y y') := by
  rw [retractSetoid_rel] at hxy hx'y' ⊢
  ext w
  obtain ⟨z, rfl⟩ := (sigma x).surjective w
  calc
    sigma (sigma x x') (sigma x z) = sigma (sigma x' x) (sigma x' z) := cycle_eq x x' z
    _ = sigma (sigma y' x) (sigma y' z) := by rw [hx'y']
    _ = sigma (sigma x y') (sigma x z) := (cycle_eq x y' z).symm
    _ = sigma (sigma y y') (sigma x z) := by rw [hxy]

/-- On any non-degenerate cycle set $X$, $\sim_\sigma$ is a two-sided congruence of $X$. -/
instance instIsCongruenceRetractOfNondegenerate [IsNondegenerate X] :
    IsCongruence X (retractSetoid X) where
  sigma_rel _ _ _ _ h₁ h₂ := retractSetoid_sigma h₁ h₂
  sigma_symm_rel x y x' y' hxy hx'y' := by
    rw [retractSetoid_rel] at hxy hx'y' ⊢
    rw [← hxy]
    have hux : sigma ((sigma x).symm x') x = sigma ((sigma x).symm y') x :=
      IsNondegenerate.bijective_sqMap.1
        (by rw [sqMap_sigma_symm_self, sqMap_sigma_symm_self, hx'y'])
    have hcomp :
        sigma (sigma ((sigma x).symm x') x) * sigma ((sigma x).symm x') =
          sigma (sigma ((sigma x).symm y') x) * sigma ((sigma x).symm y') := by
      rw [sigma_mul_sigma, sigma_mul_sigma ((sigma x).symm y') x,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx'y']
    rw [hux] at hcomp
    exact mul_left_cancel hcomp

/-- On any finite cycle set $X$, $\sim_\sigma$ is a two-sided congruence of $X$. -/
instance instIsCongruenceRetractOfFinite [Finite X] : IsCongruence X (retractSetoid X) :=
  IsCongruence.of_finite fun _ _ _ _ h₁ h₂ ↦ retractSetoid_sigma h₁ h₂

variable (X) in
/-- The retraction quotient carrier $\mathrm{Ret}(X) = X/{\sim_\sigma}$ of a cycle set $X$. -/
def Ret : Type _ := Quotient (retractSetoid X)

/-- Definitional equality for `YangBaxter.CycleSet.Ret`. -/
lemma ret_def : Ret X = Quotient (retractSetoid X) := rfl

/-- If $X$ is finite, its retraction $\mathrm{Ret}(X)$ is finite. -/
instance instFiniteRet [Finite X] : Finite (Ret X) := Quotient.finite (retractSetoid X)

/-- Canonical quotient cycle set structure on $\mathrm{Ret}(X)$ whenever $\sim_\sigma$ is a
congruence on $X$ (in particular when $X$ is non-degenerate or finite). -/
instance instCycleSetRet [IsCongruence X (retractSetoid X)] : CycleSet (Ret X) :=
  instCycleSetQuotient (retractSetoid X)

/-- The canonical projection $X \to \mathrm{Ret}(X)$. -/
def retMk (x : X) : Ret X := Quotient.mk (retractSetoid X) x

/-- Definitional equality for `YangBaxter.CycleSet.retMk`. -/
lemma retMk_def (x : X) : retMk x = Quotient.mk (retractSetoid X) x := rfl

@[simp, grind =] lemma retMk_eq_iff {x y : X} : retMk x = retMk y ↔ sigma x = sigma y :=
  Quotient.eq

/-- If $X$ is finite and non-degenerate, $\mathrm{Ret}(X)$ is non-degenerate. -/
instance instIsNondegenerateRet [Finite X] [IsNondegenerate X] : IsNondegenerate (Ret X) :=
  instIsNondegenerateQuotient (retractSetoid X)

end RetractionCongruence

section RetQuotient

variable {X : Type*} [CycleSet X] [IsCongruence X (retractSetoid X)]

/-- Left multiplication on $\mathrm{Ret}(X)$ evaluated on canonical projections. -/
@[simp, grind =] lemma sigma_retMk (x y : X) :
    sigma (retMk x) (retMk y) = retMk (sigma x y) := rfl

/-- Inverse left multiplication on $\mathrm{Ret}(X)$ evaluated on canonical projections. -/
@[simp, grind =] lemma sigma_symm_retMk (x y : X) :
    (sigma (retMk x)).symm (retMk y) = retMk ((sigma x).symm y) := rfl

/-- Squaring map on $\mathrm{Ret}(X)$ evaluated on canonical projections. -/
@[simp, grind =] lemma sqMap_retMk (x : X) :
    sqMap (Ret X) (retMk x) = retMk (sqMap X x) := rfl

variable (X) in
/-- Canonical quotient epimorphism $\pi_{\mathrm{ret}} : X \to \mathrm{Ret}(X)$ onto the
retracted cycle set. -/
def retHom : CycleSetHom X (Ret X) := quotientMk (retractSetoid X)

/-- Definitional equality for `YangBaxter.CycleSet.retHom`. -/
lemma retHom_def : retHom X = quotientMk (retractSetoid X) := rfl

@[simp, grind =] lemma retHom_apply (x : X) : retHom X x = retMk x := rfl

/-- The canonical retraction homomorphism `YangBaxter.CycleSet.retHom` is an epimorphism of cycle
sets. -/
theorem isEpimorphism_retHom : (retHom X).IsEpimorphism :=
  isEpimorphism_quotientMk (retractSetoid X)

/-- The kernel congruence of `YangBaxter.CycleSet.retHom` is `YangBaxter.CycleSet.retractSetoid`. -/
@[simp, grind =] theorem ker_retHom : Setoid.ker (retHom X) = retractSetoid X :=
  ker_quotientMk (retractSetoid X)

/-- Rump's associated Yang--Baxter solution on $\mathrm{Ret}(X)$ commutes with
`YangBaxter.CycleSet.retMk`. -/
@[grind =] theorem toYBE_retMk (x y : X) :
    toYBE (Ret X) (retMk x, retMk y) =
      Prod.map (retMk (X := X)) (retMk (X := X)) (toYBE X (x, y)) := rfl

end RetQuotient

section SimpleAndIndecomposable

universe u

variable {X : Type u} [CycleSet X]

variable (X) in
/-- The permutation group $\mathcal{G}(X) = \langle \sigma_x \mid x \in X \rangle \le
\mathrm{Sym}(X)$ of a cycle set $X$. -/
def permGroup : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range (sigma : X → Equiv.Perm X))

/-- Definitional equality for `YangBaxter.CycleSet.permGroup`. -/
lemma permGroup_def :
    permGroup X = Subgroup.closure (Set.range (sigma : X → Equiv.Perm X)) := rfl

/-- Every left multiplication $\sigma_x$ belongs to the permutation group $\mathcal{G}(X)$. -/
theorem sigma_mem_permGroup (x : X) : sigma x ∈ permGroup X := Subgroup.subset_closure ⟨x, rfl⟩

variable (X) in
/-- A cycle set $X$ is indecomposable if $X$ is nonempty and $\mathcal{G}(X)$ acts transitively on
$X$. -/
def IsIndecomposable : Prop := Nonempty X ∧ MulAction.IsPretransitive (permGroup X) X

/-- Definitional equality for `YangBaxter.CycleSet.IsIndecomposable`. -/
lemma isIndecomposable_def :
    IsIndecomposable X = (Nonempty X ∧ MulAction.IsPretransitive (permGroup X) X) := rfl

@[simp, grind =] lemma isIndecomposable_iff :
    IsIndecomposable X ↔ Nonempty X ∧ MulAction.IsPretransitive (permGroup X) X := Iff.rfl

/-- Surjective cycle set homomorphisms preserve indecomposability. -/
theorem IsIndecomposable.of_surjective {Y : Type*} [CycleSet Y] (hX : IsIndecomposable X)
    (f : CycleSetHom X Y) (hf : Function.Surjective f) : IsIndecomposable Y := by
  refine ⟨hX.1.map f, ⟨fun y₁ y₂ ↦ ?_⟩⟩
  obtain ⟨x₁, rfl⟩ := hf y₁
  obtain ⟨x₂, rfl⟩ := hf y₂
  obtain ⟨⟨g, hg⟩, hgx⟩ := hX.2.exists_smul_eq x₁ x₂
  have hpush : ∀ x : X, ∃ h ∈ permGroup Y, h (f x) = f (g x) := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, rfl⟩ x
      exact ⟨sigma (f a), sigma_mem_permGroup (f a), (f.map_sigma a x).symm⟩
    · intro x
      exact ⟨1, one_mem _, rfl⟩
    · intro g₁ g₂ _ _ ih₁ ih₂ x
      obtain ⟨h₂, hh₂, eq₂⟩ := ih₂ x
      obtain ⟨h₁, hh₁, eq₁⟩ := ih₁ (g₂ x)
      exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [Equiv.Perm.mul_apply, eq₂, eq₁]; rfl⟩
    · intro g₁ _ ih x
      obtain ⟨h₁, hh₁, eq₁⟩ := ih (g₁⁻¹ x)
      exact ⟨h₁⁻¹, inv_mem hh₁, h₁.injective ((h₁.apply_symm_apply (f x)).trans
        ((congr_arg f (g₁.apply_symm_apply x)).symm.trans eq₁.symm))⟩
  obtain ⟨h, hh, hfx⟩ := hpush x₁
  exact ⟨⟨h, hh⟩, by simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def, hfx] using congr_arg f hgx⟩

/-- If $X$ is indecomposable and $\sim_\sigma$ is a congruence on $X$, then $\mathrm{Ret}(X)$ is
indecomposable. -/
theorem IsIndecomposable.ret [IsCongruence X (retractSetoid X)] (hX : IsIndecomposable X) :
    IsIndecomposable (Ret X) :=
  hX.of_surjective (retHom X) isEpimorphism_retHom

/-- Indecomposability is invariant under cycle set isomorphism. -/
theorem isIndecomposable_congr {Y : Type*} [CycleSet Y] (e : CycleSetEquiv X Y) :
    IsIndecomposable X ↔ IsIndecomposable Y :=
  ⟨fun h ↦ h.of_surjective e.toCycleSetHom (EquivLike.surjective e),
    fun h ↦ h.of_surjective e.symm.toCycleSetHom (EquivLike.surjective e.symm)⟩

variable (X) in
/-- A cycle set $X$ is simple if $|X| > 1$ and every surjective cycle set homomorphism
$f : X \to Y$ has $|Y| \le 1$ or $f$ bijective. -/
def IsSimple : Prop :=
  Nontrivial X ∧
    ∀ ⦃Y : Type u⦄ [CycleSet Y] (f : CycleSetHom X Y),
      Function.Surjective f → Subsingleton Y ∨ Function.Bijective f

/-- Definitional equality for `YangBaxter.CycleSet.IsSimple`. -/
lemma isSimple_def :
    IsSimple X = (Nontrivial X ∧
      ∀ ⦃Y : Type u⦄ [CycleSet Y] (f : CycleSetHom X Y),
        Function.Surjective f → Subsingleton Y ∨ Function.Bijective f) := rfl

@[simp, grind =] lemma isSimple_iff :
    IsSimple X ↔ Nontrivial X ∧
      ∀ ⦃Y : Type u⦄ [CycleSet Y] (f : CycleSetHom X Y),
        Function.Surjective f → Subsingleton Y ∨ Function.Bijective f := Iff.rfl

/-- If every congruence on $X$ is $\bot$ or $\top$, any surjective homomorphism out of $X$ is
either onto a subsingleton or bijective. -/
theorem subsingleton_or_bijective_of_congruence {Y : Type*} [CycleSet Y]
    (hcongr : ∀ c : Setoid X, IsCongruence X c → c = ⊥ ∨ c = ⊤)
    (f : CycleSetHom X Y) (hf : Function.Surjective f) :
    Subsingleton Y ∨ Function.Bijective f := by
  rcases hcongr (Setoid.ker f) inferInstance with hbot | htop
  · refine Or.inr ⟨fun x₁ x₂ hx ↦ ?_, hf⟩
    have hker : (Setoid.ker f) x₁ x₂ := hx
    rwa [hbot] at hker
  · refine Or.inl ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, rfl⟩ := hf y₁
    obtain ⟨x₂, rfl⟩ := hf y₂
    exact (htop ▸ (_root_.trivial : (⊤ : Setoid X) x₁ x₂) : Setoid.ker f x₁ x₂)

/-- Construct `YangBaxter.CycleSet.IsSimple` from `Nontrivial` and triviality of congruences. -/
theorem IsSimple.of_congruence (hnt : Nontrivial X)
    (hcongr : ∀ c : Setoid X, IsCongruence X c → c = ⊥ ∨ c = ⊤) : IsSimple X :=
  ⟨hnt, fun _ _ f hf ↦ subsingleton_or_bijective_of_congruence hcongr f hf⟩

/-- On any simple cycle set $X$, every congruence is $\bot$ or $\top$. -/
theorem IsSimple.eq_bot_or_eq_top_of_isCongruence (h : IsSimple X)
    (c : Setoid X) [IsCongruence X c] : c = ⊥ ∨ c = ⊤ := by
  rcases h.2 (quotientMk c) (isEpimorphism_quotientMk c) with hsub | hbij
  · exact Or.inr (Setoid.ext fun x y ↦
      ⟨fun _ ↦ _root_.trivial,
        fun _ ↦ Quotient.exact (Subsingleton.elim (Quotient.mk c x) (Quotient.mk c y))⟩)
  · exact Or.inl (Setoid.ext fun x y ↦
      ⟨fun hxy ↦ hbij.1 (Quotient.sound hxy), fun hxy ↦ hxy ▸ c.refl x⟩)

/-- On any cycle set $X$, simplicity is equivalent to $|X| > 1$ and every congruence on $X$ being
$\bot$ or $\top$. -/
theorem isSimple_iff_congruence :
    IsSimple X ↔ Nontrivial X ∧ ∀ c : Setoid X, IsCongruence X c → c = ⊥ ∨ c = ⊤ :=
  ⟨fun h ↦ ⟨h.1, fun c hc ↦ @IsSimple.eq_bot_or_eq_top_of_isCongruence _ _ h c hc⟩,
    fun ⟨hnt, hc⟩ ↦ IsSimple.of_congruence hnt hc⟩

/-- Transfer `YangBaxter.CycleSet.IsSimple` across a cycle set equivalence. -/
theorem IsSimple.of_equiv {Y : Type*} [CycleSet Y] (hX : IsSimple X)
    (e : CycleSetEquiv X Y) : IsSimple Y := by
  have hnt : Nontrivial Y :=
    let ⟨x₁, x₂, hne⟩ := hX.1
    ⟨⟨e x₁, e x₂, fun h ↦ hne (EquivLike.injective e h)⟩⟩
  refine IsSimple.of_congruence hnt fun c hc ↦ ?_
  let _ : IsCongruence Y c := hc
  let g : CycleSetHom X (Quotient c) := (quotientMk c).comp e.toCycleSetHom
  rcases hX.eq_bot_or_eq_top_of_isCongruence (Setoid.ker g) with hbot | htop
  · refine Or.inl (Setoid.ext fun y₁ y₂ ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ c.refl y₁⟩)
    have hker : Setoid.ker g (e.symm y₁) (e.symm y₂) := by
      simp only [Setoid.ker_def, g, CycleSetHom.comp_apply, CycleSetEquiv.toCycleSetHom_apply,
        CycleSetEquiv.apply_symm_apply, quotientMk_apply]
      exact Quotient.sound hy
    rw [hbot, Setoid.bot_def] at hker
    rw [Setoid.bot_def]
    simpa only [CycleSetEquiv.apply_symm_apply] using congr_arg e hker
  · refine Or.inr (Setoid.ext fun y₁ y₂ ↦ ⟨fun _ ↦ _root_.trivial, fun _ ↦ ?_⟩)
    have hker : Setoid.ker g (e.symm y₁) (e.symm y₂) := by
      rw [htop]
      exact _root_.trivial
    simp only [Setoid.ker_def, g, CycleSetHom.comp_apply, CycleSetEquiv.toCycleSetHom_apply,
      CycleSetEquiv.apply_symm_apply, quotientMk_apply] at hker
    exact Quotient.exact hker

/-- Simplicity is invariant under cycle set isomorphism. -/
theorem isSimple_congr {Y : Type*} [CycleSet Y] (e : CycleSetEquiv X Y) :
    IsSimple X ↔ IsSimple Y :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every cycle set of cardinality $2$ is simple. -/
theorem isSimple_of_natCard_eq_two (hcard : Nat.card X = 2) : IsSimple X := by
  classical
  have hfin : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine IsSimple.of_congruence hnt fun c _ ↦ ?_
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, y, hcxy, hyx⟩ : ∃ x y : X, c x y ∧ y ≠ x := by
      by_contra! hall
      exact hbot (Setoid.ext fun x y ↦ ⟨fun hxy ↦ (hall x y hxy).symm, fun hxy ↦ hxy ▸ c.refl x⟩)
    obtain ⟨y', _, hy'uniq⟩ := (Nat.card_eq_two_iff' x).mp hcard
    have hcx : ∀ z : X, c x z := fun z ↦
      if hzx : z = x then hzx ▸ c.refl x
      else (hy'uniq z hzx).trans (hy'uniq y hyx).symm ▸ hcxy
    exact Setoid.ext fun a b ↦ ⟨fun _ ↦ _root_.trivial, fun _ ↦ c.trans (c.symm (hcx a)) (hcx b)⟩

end SimpleAndIndecomposable

section TrivialModels

/-- On $\mathbb{Z}/3\mathbb{Z}$, `YangBaxter.CycleSet.trivial` is not simple because the partition
into $\{0\}$ and $\{1, 2\}$ is a congruence distinct from $\bot$ and $\top$. -/
theorem not_isSimple_trivial_zmod_three : ¬ @IsSimple (ZMod 3) (trivial (ZMod 3)) := by
  let _ : CycleSet (ZMod 3) := trivial (ZMod 3)
  intro hsimp
  let c : Setoid (ZMod 3) := Setoid.ker fun x : ZMod 3 ↦ decide (x = 0)
  have hc : IsCongruence (ZMod 3) c := ⟨fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩
  rcases @IsSimple.eq_bot_or_eq_top_of_isCongruence (ZMod 3) _ hsimp c hc with hbot | htop
  · have h12 : c 1 2 := rfl
    rw [hbot, Setoid.bot_def] at h12
    exact absurd h12 (by decide)
  · have h01 : c 0 1 := by
      rw [htop]
      exact _root_.trivial
    exact Bool.noConfusion h01

/-- On any nontrivial type $Y$, `YangBaxter.CycleSet.trivial` is not indecomposable. -/
theorem not_isIndecomposable_trivial {Y : Type*} [Nontrivial Y] :
    ¬ @IsIndecomposable Y (trivial Y) := by
  let _ : CycleSet Y := trivial Y
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  intro hind
  obtain ⟨⟨g, hg⟩, hgab⟩ := hind.2.exists_smul_eq a b
  have hg_one : g = 1 :=
    Subgroup.closure_induction
      (fun _ ⟨x, hx⟩ ↦ hx ▸ Equiv.ext fun z ↦ trivial_sigma_apply Y x z) rfl
      (fun _ _ _ _ hx hy ↦ hx.symm ▸ hy.symm ▸ one_mul 1) (fun _ _ hx ↦ hx.symm ▸ inv_one) hg
  exact hab (by simpa only [Subgroup.mk_smul, hg_one, one_smul] using hgab)

end TrivialModels

section ZModCycleSet

/-- The canonical cyclic shift cycle set structure on $\mathbb{Z}/n\mathbb{Z}$ (`ZMod`), where
every left multiplication $\sigma_x : \mathrm{ZMod}\,n \to \mathrm{ZMod}\,n$ is
$y \mapsto y + 1$. -/
@[instance_reducible] def zmod (n : ℕ) : CycleSet (ZMod n) where
  sigma _ := Equiv.addRight (1 : ZMod n)
  cycle_eq _ _ _ := rfl

attribute [local instance] zmod

@[simp, grind =] lemma zmod_sigma_apply (n : ℕ) (x y : ZMod n) : sigma x y = y + 1 := rfl

@[simp, grind =] lemma zmod_sigma_symm_apply (n : ℕ) (x y : ZMod n) :
    (sigma x).symm y = y - 1 := (sub_eq_add_neg y 1).symm

/-- For every $n \in \mathbb{N}$, `YangBaxter.CycleSet.zmod` on $\mathbb{Z}/n\mathbb{Z}$ is
non-degenerate. -/
theorem isNondegenerate_zmod (n : ℕ) : IsNondegenerate (ZMod n) :=
  ⟨(Equiv.addRight (1 : ZMod n)).bijective⟩

/-- The cyclic shift cycle set on $\mathbb{Z}/2\mathbb{Z}$ is simple. -/
theorem isSimple_zmod_two : IsSimple (ZMod 2) :=
  isSimple_of_natCard_eq_two (by rw [Nat.card_eq_fintype_card, ZMod.card 2])

/-- The cyclic shift cycle set on $\mathbb{Z}/2\mathbb{Z}$ is indecomposable. -/
theorem isIndecomposable_zmod_two : IsIndecomposable (ZMod 2) :=
  ⟨⟨0⟩, ⟨fun x y ↦
    ((by decide : ∀ a b : ZMod 2, ∃ k : Fin 2, (Equiv.addRight (1 : ZMod 2) ^ k.val) a = b)
      x y).elim fun k hk ↦ ⟨⟨sigma (0 : ZMod 2), sigma_mem_permGroup 0⟩ ^ k.val, hk⟩⟩⟩

end ZModCycleSet

section RumpFourCycleSet

/-- Left multiplication permutations for Rump's $4$-element cycle set on $\{0, 1, 2, 3\}$:
$\sigma_x(y) = y + 1$ for $x \in \{0, 2\}$ and $\sigma_x(y) = y - 1$ for $x \in \{1, 3\}$. -/
def rumpFourSigma (x : Fin 4) : Equiv.Perm (Fin 4) :=
  if x.val % 2 = 0 then Equiv.addRight 1 else (Equiv.addRight 1).symm

/-- Definitional equality for `YangBaxter.CycleSet.rumpFourSigma`. -/
lemma rumpFourSigma_def (x : Fin 4) :
    rumpFourSigma x = if x.val % 2 = 0 then Equiv.addRight 1 else (Equiv.addRight 1).symm := rfl

@[simp, grind =] lemma rumpFourSigma_apply (x y : Fin 4) :
    rumpFourSigma x y = if x.val % 2 = 0 then y + 1 else y - 1 :=
  (by decide : ∀ a b : Fin 4, rumpFourSigma a b = if a.val % 2 = 0 then b + 1 else b - 1) x y

@[simp, grind =] lemma rumpFourSigma_symm_apply (x y : Fin 4) :
    (rumpFourSigma x).symm y = if x.val % 2 = 0 then y - 1 else y + 1 :=
  (by decide :
    ∀ a b : Fin 4, (rumpFourSigma a).symm b = if a.val % 2 = 0 then b - 1 else b + 1) x y

/-- Rump's $4$-element cycle set structure on $\{0, 1, 2, 3\}$. -/
@[instance_reducible] def rumpFour : CycleSet (Fin 4) where
  sigma := rumpFourSigma
  cycle_eq := by decide

attribute [local instance] zmod rumpFour

@[simp, grind =] lemma rumpFour_sigma_eq (x : Fin 4) : sigma x = rumpFourSigma x := rfl

/-- In Rump's $4$-element cycle set, $\sigma_0 \neq \sigma_1$. -/
theorem rumpFourSigma_zero_ne_one : rumpFourSigma 0 ≠ rumpFourSigma 1 := fun h ↦
  absurd (congr_arg (fun p : Equiv.Perm (Fin 4) ↦ p 0) h) (by decide)

/-- Rump's $4$-element cycle set on $\{0, 1, 2, 3\}$ is non-degenerate. -/
theorem isNondegenerate_rumpFour : IsNondegenerate (Fin 4) :=
  isNondegenerate_iff_injective.mpr (by decide)

/-- Rump's $4$-element cycle set on $\{0, 1, 2, 3\}$ is indecomposable. -/
theorem isIndecomposable_rumpFour : IsIndecomposable (Fin 4) :=
  ⟨⟨0⟩, ⟨fun x y ↦
    ((by decide : ∀ a b : Fin 4, ∃ k : Fin 4, (rumpFourSigma 0 ^ k.val) a = b) x y).elim
      fun k hk ↦ ⟨⟨sigma (0 : Fin 4), sigma_mem_permGroup 0⟩ ^ k.val, hk⟩⟩⟩

/-- Rump's associated Yang--Baxter solution on $\{0, 1, 2, 3\}$ is distinct from `Prod.swap`. -/
theorem toYBE_rumpFour_ne_swap : toYBE (Fin 4) ≠ Prod.swap := fun h ↦
  absurd (congr_fun h (0, 0)) (by decide)

/-- In `rumpFour`, $\sigma_x = \sigma_y$ holds if and only if $x \equiv y \pmod 2$. -/
theorem rumpFourSigma_eq_iff_parity (x y : Fin 4) :
    rumpFourSigma x = rumpFourSigma y ↔ (x.val : ZMod 2) = (y.val : ZMod 2) :=
  Equiv.ext_iff.trans ((by decide : ∀ a b : Fin 4,
    (∀ z, rumpFourSigma a z = rumpFourSigma b z) ↔ (a.val : ZMod 2) = (b.val : ZMod 2)) x y)

/-- The retraction congruence of `YangBaxter.CycleSet.rumpFour` is distinct from $\bot$. -/
theorem retractSetoid_rumpFour_ne_bot : retractSetoid (Fin 4) ≠ ⊥ := by
  intro hbot
  have h02 : retractSetoid (Fin 4) 0 2 := Equiv.ext (by decide)
  rw [hbot, Setoid.bot_def] at h02
  exact absurd h02 (by decide)

/-- The retraction congruence of `YangBaxter.CycleSet.rumpFour` is distinct from $\top$. -/
theorem retractSetoid_rumpFour_ne_top : retractSetoid (Fin 4) ≠ ⊤ := by
  intro htop
  refine rumpFourSigma_zero_ne_one ?_
  rw [← rumpFour_sigma_eq, ← rumpFour_sigma_eq, ← retractSetoid_rel, htop]
  exact _root_.trivial

/-- Rump's $4$-element cycle set is not simple. -/
theorem not_isSimple_rumpFour : ¬ IsSimple (Fin 4) := fun hsimp ↦
  (hsimp.eq_bot_or_eq_top_of_isCongruence (retractSetoid (Fin 4))).elim
    retractSetoid_rumpFour_ne_bot retractSetoid_rumpFour_ne_top

/-- The canonical retraction epimorphism on `YangBaxter.CycleSet.rumpFour` is not bijective. -/
theorem not_bijective_retHom_rumpFour : ¬ Function.Bijective (retHom (Fin 4)) := fun hbij ↦
  absurd (hbij.1 (Quotient.sound (Equiv.ext (by decide)) : retHom (Fin 4) 0 = retHom (Fin 4) 2))
    (by decide)

/-- Explicit cycle set isomorphism $\mathrm{Ret}(\{0, 1, 2, 3\}) \simeq \mathbb{Z}/2\mathbb{Z}$
identifying the retraction of `YangBaxter.CycleSet.rumpFour` with the cyclic shift cycle set on
$\mathbb{Z}/2\mathbb{Z}$. -/
def retRumpFourEquivZModTwo : CycleSetEquiv (Ret (Fin 4)) (ZMod 2) where
  toFun := Quotient.lift (fun x : Fin 4 ↦ (x.val : ZMod 2))
    fun x y h ↦ (rumpFourSigma_eq_iff_parity x y).mp h
  invFun u := retMk ⟨u.val, lt_trans (ZMod.val_lt u) (by decide)⟩
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound
    ((rumpFourSigma_eq_iff_parity _ x).mpr (ZMod.natCast_zmod_val (x.val : ZMod 2)))
  right_inv u := ZMod.natCast_zmod_val u
  map_sigma' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ (by decide)

/-- Definitional equality for `YangBaxter.CycleSet.retRumpFourEquivZModTwo`. -/
lemma retRumpFourEquivZModTwo_def :
    (retRumpFourEquivZModTwo : Ret (Fin 4) → ZMod 2) =
      Quotient.lift (fun x : Fin 4 ↦ (x.val : ZMod 2))
        fun x y h ↦ (rumpFourSigma_eq_iff_parity x y).mp h := rfl

@[simp, grind =] lemma retRumpFourEquivZModTwo_apply (x : Fin 4) :
    retRumpFourEquivZModTwo (retMk x) = (x.val : ZMod 2) := rfl

@[simp, grind =] lemma retRumpFourEquivZModTwo_symm_apply (u : ZMod 2) :
    retRumpFourEquivZModTwo.symm u = retMk ⟨u.val, lt_trans (ZMod.val_lt u) (by decide)⟩ := rfl

/-- The retracted cycle set $\mathrm{Ret}(\mathrm{Fin}\,4)$ of `rumpFour` is simple. -/
theorem isSimple_ret_rumpFour : IsSimple (Ret (Fin 4)) :=
  (isSimple_congr retRumpFourEquivZModTwo).mpr isSimple_zmod_two

end RumpFourCycleSet

section Witnesses

/-- Positive witness for `YangBaxter.CycleSet.IsIndecomposable` on a nontrivial carrier. -/
theorem exists_nontrivial_isIndecomposable :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ @IsIndecomposable Y inst :=
  ⟨Fin 4, rumpFour, inferInstance, isIndecomposable_rumpFour⟩

/-- Negative witness for `YangBaxter.CycleSet.IsIndecomposable` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isIndecomposable :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @IsIndecomposable Y inst :=
  ⟨ZMod 2, trivial (ZMod 2), inferInstance, not_isIndecomposable_trivial⟩

/-- Positive witness for `YangBaxter.CycleSet.IsSimple` on a nontrivial carrier. -/
theorem exists_nontrivial_isSimple :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ @IsSimple Y inst :=
  ⟨ZMod 2, zmod 2, inferInstance, isSimple_zmod_two⟩

/-- Negative witness for `YangBaxter.CycleSet.IsSimple` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isSimple :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @IsSimple Y inst :=
  ⟨Fin 4, rumpFour, inferInstance, not_isSimple_rumpFour⟩

end Witnesses

end YangBaxter.CycleSet
