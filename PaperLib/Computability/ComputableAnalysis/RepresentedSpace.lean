module

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.Weihrauch.Representation

/-!
# Represented Spaces, Realizers, and Computable Maps

This module develops Type-2 Effectivity over the canonical partial surjective representation type
`Weihrauch.Representation` (`PaperLib.Computability.Weihrauch.Representation`) and the prefix-
monotone word-machine framework (`PaperLib.Computability.ComputableAnalysis.WordMachine`):

- Computable points (`Weihrauch.Representation.IsComputablePoint`) and computable equivalence of
  representations (`Weihrauch.Representation.ComputablyEquiv`).
- Realizers (`Computability.IsRealizer`), represented continuous partial maps
  (`Computability.IsContinuousMap`), and represented computable partial maps
  (`Computability.IsComputableMap`).
- Closure under identities, constants, partial and total composition, preservation of computable
  points, and invariance of computable points and computable maps under computable equivalence.
- Computable-analysis representations (`Weihrauch.Representation.ofDenumerable`,
  `Weihrauch.Representation.bool`, `Weihrauch.Representation.cantor`), computability of projections,
  injections, and coordinate maps for the canonical `Weihrauch.Representation` constructions
  (`idBaire`, `natRep`, `prod`, `sum`, `piNat`, `subtype`), and the characterization
  `Computability.isComputableMap_natRep_iff` of computable sequences $\mathbb{N} \to Y$.
- Nontrivial positive and negative separation witnesses for
  `Weihrauch.Representation.IsComputablePoint`, `Computability.IsContinuousMap`,
  `Computability.IsComputableMap`, and `Weihrauch.Representation.ComputablyEquiv`.

## Main declarations

- `Weihrauch.Representation.IsComputablePoint`, `Weihrauch.Representation.ComputablyEquiv`:
  computable points and computable equivalence on canonical `Weihrauch.Representation`.
- `Computability.IsRealizer`, `Computability.IsContinuousMap`, `Computability.IsComputableMap`:
  realizers, continuous maps, and computable maps between represented spaces.
- `Computability.IsComputableMap.comp`, `Computability.IsComputableMap.comp_total`,
  `Computability.IsComputableMap.isComputablePoint_of_mem`,
  `Weihrauch.Representation.ComputablyEquiv.isComputablePoint_iff`,
  `Weihrauch.Representation.ComputablyEquiv.isComputableMap_congr`: closure and invariance API.
- `Weihrauch.Representation.ofDenumerable`, `Weihrauch.Representation.bool`,
  `Weihrauch.Representation.cantor`, `Computability.isComputableMap_natRep_iff`: discrete/Cantor
  representations and computable-sequence characterization.
-/

public section

/-! ### Stream-operation compatibility with `Weihrauch` -/

namespace Computability

/-- `fstStream` coincides with `Weihrauch.evenSubseq`. -/
theorem fstStream_eq_evenSubseq : fstStream = Weihrauch.evenSubseq := by
  ext p n; simp

/-- `sndStream` coincides with `Weihrauch.oddSubseq`. -/
theorem sndStream_eq_oddSubseq : sndStream = Weihrauch.oddSubseq := by
  ext p n; simp

/-- `tupleStream` coincides with `Weihrauch.pairSeq`. -/
theorem tupleStream_eq_pairSeq : tupleStream = Weihrauch.pairSeq := by
  ext ps m; simp

/-- `untupleStream` coincides with `Weihrauch.unpairSeq`. -/
theorem untupleStream_eq_unpairSeq : untupleStream = Weihrauch.unpairSeq := by
  ext p n k; simp

/-- `tailStream` coincides with `Weihrauch.tailSeq`. -/
theorem tailStream_eq_tailSeq : tailStream = Weihrauch.tailSeq := by
  ext p n; simp

/-- `pairStream p q` agrees pointwise with `Weihrauch.interleaveSeq p q`. -/
theorem pairStream_eq_interleaveSeq (p q : ℕ → ℕ) :
    pairStream p q = Weihrauch.interleaveSeq p q := by
  ext m
  rw [pairStream_apply, Weihrauch.interleaveSeq_def]
  have hdiv : m.div2 = m / 2 := Nat.div2_val m
  have hmod : m % 2 = m.bodd.toNat := Nat.mod_two_of_bodd m
  cases hodd : m.bodd <;> simp [hdiv, hmod, hodd]

/-- `prependTag t p` agrees pointwise with `Weihrauch.prependNat t p`. -/
theorem prependTag_eq_prependNat (t : ℕ) (p : ℕ → ℕ) :
    prependTag t p = Weihrauch.prependNat t p := by
  ext (_ | n) <;> simp

/-- Even subsequence of `pairStream p q` recovers `p`. -/
@[simp]
theorem evenSubseq_pairStream (p q : ℕ → ℕ) : Weihrauch.evenSubseq (pairStream p q) = p := by
  rw [← fstStream_eq_evenSubseq, fstStream_pairStream]

/-- Odd subsequence of `pairStream p q` recovers `q`. -/
@[simp]
theorem oddSubseq_pairStream (p q : ℕ → ℕ) : Weihrauch.oddSubseq (pairStream p q) = q := by
  rw [← sndStream_eq_oddSubseq, sndStream_pairStream]

/-- Unpairing `tupleStream ps` at coordinate `k` recovers `ps k`. -/
@[simp]
theorem unpairSeq_tupleStream (ps : ℕ → ℕ → ℕ) (k : ℕ) :
    Weihrauch.unpairSeq (tupleStream ps) k = ps k := by
  rw [← untupleStream_eq_unpairSeq, untupleStream_tupleStream]

/-- Dropping the head of `prependTag t p` via `Weihrauch.tailSeq` recovers `p`. -/
@[simp]
theorem tailSeq_prependTag (t : ℕ) (p : ℕ → ℕ) : Weihrauch.tailSeq (prependTag t p) = p := by
  rw [← tailStream_eq_tailSeq, tailStream_prependTag]

end Computability

/-! ### Computable points on `Weihrauch.Representation` -/

namespace Weihrauch.Representation

variable {X : Type*}

/-- A point $x \in X$ is $\delta$-computable if it admits a computable $\delta$-name
$p : \mathbb{N} \to \mathbb{N}$. -/
def IsComputablePoint (δ : Representation X) (x : X) : Prop :=
  ∃ p : ℕ → ℕ, Computable p ∧ x ∈ δ p

/-- Definitional equality for `Weihrauch.Representation.IsComputablePoint`. -/
theorem isComputablePoint_def (δ : Representation X) (x : X) :
    δ.IsComputablePoint x = ∃ p : ℕ → ℕ, Computable p ∧ x ∈ δ p := by rfl

/-- Unfolding equivalence for `Weihrauch.Representation.IsComputablePoint`. -/
@[simp, grind =]
theorem isComputablePoint_iff {δ : Representation X} {x : X} :
    δ.IsComputablePoint x ↔ ∃ p : ℕ → ℕ, Computable p ∧ x ∈ δ p := Iff.rfl

end Weihrauch.Representation

/-! ### Realizers, continuous maps, and computable maps -/

namespace Computability

open Weihrauch

section Realizers

/-- A partial Baire-space operator $F : (\mathbb{N} \to \mathbb{N}) \rightharpoonup
(\mathbb{N} \to \mathbb{N})$ realizes a partial map $f : X \rightharpoonup Y$ with respect to
$(\delta_X, \delta_Y)$ if for every $\delta_X$-name $p$ of $x$ with $y \in f(x)$, $F(p)$ converges
to a $\delta_Y$-name $q$ of $y$. -/
def IsRealizer {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ δX p → y ∈ f x → ∃ q ∈ F p, y ∈ δY q

/-- Definitional equality for `IsRealizer`. -/
theorem isRealizer_def {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsRealizer δX δY f F =
      ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ δX p → y ∈ f x → ∃ q ∈ F p, y ∈ δY q := by rfl

/-- Unfolding equivalence for `IsRealizer`. -/
@[simp, grind =]
theorem isRealizer_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f : X →. Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsRealizer δX δY f F ↔
      ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ δX p → y ∈ f x → ∃ q ∈ F p, y ∈ δY q := Iff.rfl

/-- Characterization of realizers for the partial lift `(f : X →. Y)` of a total map `f : X → Y`. -/
theorem isRealizer_lift_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f : X → Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsRealizer δX δY (f : X →. Y) F ↔
      ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δX p → ∃ q ∈ F p, f x ∈ δY q := by
  simp

/-- `PFun.id (ℕ → ℕ)` realizes `PFun.id X` on any representation `δ`. -/
theorem IsRealizer.id {X : Type*} (δ : Representation X) :
    IsRealizer δ δ (PFun.id X) (PFun.id (ℕ → ℕ)) := by
  intro p x y hxp hy
  rw [PFun.id_apply, Part.mem_some_iff] at hy
  subst hy
  exact ⟨p, Part.mem_some p, hxp⟩

/-- Realizers compose under `PFun.comp` and Kleisli composition on Baire space. -/
theorem IsRealizer.comp {X Y Z : Type*} {δX : Representation X} {δY : Representation Y}
    {δZ : Representation Z} {g : Y →. Z} {f : X →. Y}
    {G F : (ℕ → ℕ) →. (ℕ → ℕ)} (hG : IsRealizer δY δZ g G) (hF : IsRealizer δX δY f F) :
    IsRealizer δX δZ (g.comp f) (fun p ↦ (F p).bind G) := by
  intro p x z hxp hxz
  obtain ⟨y, hyx, hzy⟩ := Part.mem_bind_iff.mp hxz
  obtain ⟨q, hqp, hyq⟩ := hF hxp hyx
  obtain ⟨r, hrq, hzr⟩ := hG hyq hzy
  exact ⟨r, Part.mem_bind_iff.mpr ⟨q, hqp, hrq⟩, hzr⟩

/-- A partial map $f : X \rightharpoonup Y$ is $(\delta_X, \delta_Y)$-continuous if it admits a
Type-2 continuous realizer on Baire space. -/
def IsContinuousMap {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsRealizer δX δY f F

/-- Definitional equality for `IsContinuousMap`. -/
theorem isContinuousMap_def {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) :
    IsContinuousMap δX δY f =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsRealizer δX δY f F := by rfl

/-- Unfolding equivalence for `IsContinuousMap`. -/
@[simp, grind =]
theorem isContinuousMap_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f : X →. Y} :
    IsContinuousMap δX δY f ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Continuous F ∧ IsRealizer δX δY f F := Iff.rfl

/-- A partial map $f : X \rightharpoonup Y$ is $(\delta_X, \delta_Y)$-computable if it admits a
Type-2 computable realizer on Baire space. -/
def IsComputableMap {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsRealizer δX δY f F

/-- Definitional equality for `IsComputableMap`. -/
theorem isComputableMap_def {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) :
    IsComputableMap δX δY f =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsRealizer δX δY f F := by rfl

/-- Unfolding equivalence for `IsComputableMap`. -/
@[simp, grind =]
theorem isComputableMap_iff {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f : X →. Y} :
    IsComputableMap δX δY f ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsRealizer δX δY f F := Iff.rfl

end Realizers

/-! ### Closure properties and point preservation -/

section Closure

/-- Every $(\delta_X, \delta_Y)$-computable partial map is $(\delta_X, \delta_Y)$-continuous. -/
theorem IsComputableMap.isContinuousMap {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} (hf : IsComputableMap δX δY f) :
    IsContinuousMap δX δY f := by
  obtain ⟨F, hF, hreal⟩ := hf
  exact ⟨F, hF.isType2Continuous, hreal⟩

/-- The partial identity map `PFun.id X` is computable with respect to any representation `δ`. -/
theorem IsComputableMap.id {X : Type*} (δ : Representation X) :
    IsComputableMap δ δ (PFun.id X) :=
  ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, IsRealizer.id δ⟩

/-- The partial identity map `PFun.id X` is continuous with respect to any representation `δ`. -/
theorem IsContinuousMap.id {X : Type*} (δ : Representation X) :
    IsContinuousMap δ δ (PFun.id X) :=
  (IsComputableMap.id δ).isContinuousMap

/-- Any constant total map is $(\delta_X, \delta_Y)$-continuous. -/
theorem IsContinuousMap.const {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (y₀ : Y) : IsContinuousMap δX δY ((fun _ : X ↦ y₀) : X →. Y) := by
  obtain ⟨q₀, hq₀⟩ := δY.exists_mem y₀
  refine ⟨fun _ ↦ Part.some q₀, IsType2Continuous.const q₀, isRealizer_lift_iff.mpr ?_⟩
  exact fun _ _ _ ↦ ⟨q₀, Part.mem_some q₀, hq₀⟩

/-- A constant total map with a $\delta_Y$-computable target point is $(\delta_X, \delta_Y)$-
computable. -/
theorem IsComputableMap.const {X Y : Type*} (δX : Representation X) {δY : Representation Y}
    {y₀ : Y} (hy₀ : δY.IsComputablePoint y₀) :
    IsComputableMap δX δY ((fun _ : X ↦ y₀) : X →. Y) := by
  obtain ⟨q₀, hcq₀, hq₀⟩ := hy₀
  refine ⟨fun _ ↦ Part.some q₀, IsType2Computable.const hcq₀, isRealizer_lift_iff.mpr ?_⟩
  exact fun _ _ _ ↦ ⟨q₀, Part.mem_some q₀, hq₀⟩

/-- Represented continuous partial maps are closed under `PFun.comp`. -/
theorem IsContinuousMap.comp {X Y Z : Type*} {δX : Representation X} {δY : Representation Y}
    {δZ : Representation Z} {g : Y →. Z} {f : X →. Y}
    (hg : IsContinuousMap δY δZ g) (hf : IsContinuousMap δX δY f) :
    IsContinuousMap δX δZ (g.comp f) := by
  obtain ⟨G, hG, hrG⟩ := hg; obtain ⟨F, hF, hrF⟩ := hf
  exact ⟨fun p ↦ (F p).bind G, hG.comp hF, hrG.comp hrF⟩

/-- Represented computable partial maps are closed under `PFun.comp`. -/
theorem IsComputableMap.comp {X Y Z : Type*} {δX : Representation X} {δY : Representation Y}
    {δZ : Representation Z} {g : Y →. Z} {f : X →. Y}
    (hg : IsComputableMap δY δZ g) (hf : IsComputableMap δX δY f) :
    IsComputableMap δX δZ (g.comp f) := by
  obtain ⟨G, hG, hrG⟩ := hg; obtain ⟨F, hF, hrF⟩ := hf
  exact ⟨fun p ↦ (F p).bind G, hG.comp hF, hrG.comp hrF⟩

/-- Represented continuous total maps are closed under ordinary function composition. -/
theorem IsContinuousMap.comp_total {X Y Z : Type*} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y → Z} {f : X → Y}
    (hg : IsContinuousMap δY δZ (g : Y →. Z)) (hf : IsContinuousMap δX δY (f : X →. Y)) :
    IsContinuousMap δX δZ ((g ∘ f : X → Z) : X →. Z) := by
  rw [PFun.coe_comp g f]
  exact hg.comp hf

/-- Represented computable total maps are closed under ordinary function composition. -/
theorem IsComputableMap.comp_total {X Y Z : Type*} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y → Z} {f : X → Y}
    (hg : IsComputableMap δY δZ (g : Y →. Z)) (hf : IsComputableMap δX δY (f : X →. Y)) :
    IsComputableMap δX δZ ((g ∘ f : X → Z) : X →. Z) := by
  rw [PFun.coe_comp g f]
  exact hg.comp hf

/-- Evaluating a $(\delta_X, \delta_Y)$-computable partial map at a $\delta_X$-computable point
produces a $\delta_Y$-computable point whenever defined. -/
theorem IsComputableMap.isComputablePoint_of_mem {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} (hf : IsComputableMap δX δY f)
    {x : X} {y : Y} (hx : δX.IsComputablePoint x) (hy : y ∈ f x) :
    δY.IsComputablePoint y := by
  obtain ⟨F, hF, hreal⟩ := hf
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨q, hqp, hyq⟩ := hreal hxp hy
  exact ⟨q, hF.computable_of_mem hp hqp, hyq⟩

/-- Evaluating a $(\delta_X, \delta_Y)$-computable total map at a $\delta_X$-computable point
yields a $\delta_Y$-computable point. -/
theorem IsComputableMap.isComputablePoint_apply {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X → Y} (hf : IsComputableMap δX δY (f : X →. Y))
    {x : X} (hx : δX.IsComputablePoint x) :
    δY.IsComputablePoint (f x) :=
  hf.isComputablePoint_of_mem hx (Part.mem_some (f x))

end Closure

end Computability

/-! ### Computable equivalence of representations -/

namespace Weihrauch.Representation

open Computability

/-- Two representations $\delta_1, \delta_2$ of the same type $X$ are computably equivalent if the
identity on $X$ is computable in both directions. -/
def ComputablyEquiv {X : Type*} (δ₁ δ₂ : Representation X) : Prop :=
  IsComputableMap δ₁ δ₂ (PFun.id X) ∧ IsComputableMap δ₂ δ₁ (PFun.id X)

/-- Definitional equality for `Weihrauch.Representation.ComputablyEquiv`. -/
theorem computablyEquiv_def {X : Type*} (δ₁ δ₂ : Representation X) :
    δ₁.ComputablyEquiv δ₂ =
      (IsComputableMap δ₁ δ₂ (PFun.id X) ∧ IsComputableMap δ₂ δ₁ (PFun.id X)) := by rfl

/-- Unfolding equivalence for `Weihrauch.Representation.ComputablyEquiv`. -/
@[simp, grind =]
theorem computablyEquiv_iff {X : Type*} {δ₁ δ₂ : Representation X} :
    δ₁.ComputablyEquiv δ₂ ↔
      IsComputableMap δ₁ δ₂ (PFun.id X) ∧ IsComputableMap δ₂ δ₁ (PFun.id X) := Iff.rfl

namespace ComputablyEquiv

variable {X Y : Type*}

/-- Computable equivalence of representations is reflexive. -/
@[refl]
theorem refl (δ : Representation X) : δ.ComputablyEquiv δ :=
  ⟨IsComputableMap.id δ, IsComputableMap.id δ⟩

/-- Computable equivalence of representations is symmetric. -/
@[symm]
theorem symm {δ₁ δ₂ : Representation X} (h : δ₁.ComputablyEquiv δ₂) :
    δ₂.ComputablyEquiv δ₁ :=
  ⟨h.2, h.1⟩

/-- Computable equivalence of representations is transitive. -/
theorem trans {δ₁ δ₂ δ₃ : Representation X}
    (h₁₂ : δ₁.ComputablyEquiv δ₂) (h₂₃ : δ₂.ComputablyEquiv δ₃) :
    δ₁.ComputablyEquiv δ₃ := by
  refine ⟨?_, ?_⟩
  · have h := h₂₃.1.comp h₁₂.1
    rwa [PFun.id_comp] at h
  · have h := h₁₂.2.comp h₂₃.2
    rwa [PFun.id_comp] at h

/-- `Weihrauch.Representation.ComputablyEquiv` is an equivalence relation on `Representation X`. -/
theorem equivalence : Equivalence (@ComputablyEquiv X) :=
  ⟨refl, symm, trans⟩

/-- Computably equivalent representations have the exact same computable points. -/
theorem isComputablePoint_iff {δ₁ δ₂ : Representation X}
    (h : δ₁.ComputablyEquiv δ₂) {x : X} :
    δ₁.IsComputablePoint x ↔ δ₂.IsComputablePoint x :=
  ⟨fun hx ↦ h.1.isComputablePoint_of_mem hx (Part.mem_some x),
    fun hx ↦ h.2.isComputablePoint_of_mem hx (Part.mem_some x)⟩

/-- Computability of partial maps is invariant under replacing domain and codomain representations
by computably equivalent ones. -/
theorem isComputableMap_congr {δX₁ δX₂ : Representation X} {δY₁ δY₂ : Representation Y}
    (hX : δX₁.ComputablyEquiv δX₂) (hY : δY₁.ComputablyEquiv δY₂) {f : X →. Y} :
    IsComputableMap δX₁ δY₁ f ↔ IsComputableMap δX₂ δY₂ f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h := hY.1.comp (hf.comp hX.2)
    rwa [PFun.comp_id, PFun.id_comp] at h
  · have h := hY.2.comp (hf.comp hX.1)
    rwa [PFun.comp_id, PFun.id_comp] at h

end ComputablyEquiv

/-! ### Computable-analysis representations and computable-point lemmas -/

/-- A stream in Baire space is `Representation.idBaire`-computable iff it is `Computable`. -/
theorem isComputablePoint_idBaire_iff {p : ℕ → ℕ} :
    idBaire.IsComputablePoint p ↔ Computable p := by
  simp

/-- Every natural number is a computable point of `Representation.natRep`. -/
theorem isComputablePoint_natRep (n : ℕ) : natRep.IsComputablePoint n :=
  ⟨fun _ ↦ n, Computable.const n, Part.mem_some n⟩

/-- Canonical representation of any `[Denumerable α]` decoding `p 0` via `Denumerable.ofNat`. -/
def ofDenumerable (α : Type*) [Denumerable α] : Representation α where
  toPFun p := Part.some (Denumerable.ofNat α (p 0))
  surjective a := ⟨fun _ ↦ Encodable.encode a, by simp⟩

/-- Definitional equality for `Weihrauch.Representation.ofDenumerable`. -/
theorem ofDenumerable_def (α : Type*) [Denumerable α] :
    ofDenumerable α =
      ⟨fun p ↦ Part.some (Denumerable.ofNat α (p 0)),
        fun a ↦ ⟨fun _ ↦ Encodable.encode a, by simp⟩⟩ := by rfl

/-- Evaluating `ofDenumerable α` at `p` decodes `p 0`. -/
@[simp, grind =]
theorem ofDenumerable_apply (α : Type*) [Denumerable α] (p : ℕ → ℕ) :
    ofDenumerable α p = Part.some (Denumerable.ofNat α (p 0)) := by rfl

/-- Membership in `ofDenumerable α p` holds iff equality with `Denumerable.ofNat α (p 0)`. -/
theorem mem_ofDenumerable_iff {α : Type*} [Denumerable α] {p : ℕ → ℕ} {a : α} :
    a ∈ ofDenumerable α p ↔ a = Denumerable.ofNat α (p 0) := by simp

/-- Every element of a denumerable type is computable under `ofDenumerable`. -/
theorem isComputablePoint_ofDenumerable (α : Type*) [Denumerable α] (a : α) :
    (ofDenumerable α).IsComputablePoint a :=
  ⟨fun _ ↦ Encodable.encode a, Computable.const _, by simp⟩

/-- Partial representation of `Bool` mapping $p(0) = 0$ to `false`, $p(0) = 1$ to `true`, and
diverging for $p(0) \ge 2$. -/
def bool : Representation Bool where
  toPFun p :=
    match p 0 with
    | 0 => Part.some false
    | 1 => Part.some true
    | _ + 2 => Part.none
  surjective b := by
    cases b
    · exact ⟨fun _ ↦ 0, Part.mem_some false⟩
    · exact ⟨fun _ ↦ 1, Part.mem_some true⟩

/-- Definitional equality for `Weihrauch.Representation.bool` on streams. -/
theorem bool_apply_def (p : ℕ → ℕ) :
    bool p =
      match p 0 with
      | 0 => Part.some false
      | 1 => Part.some true
      | _ + 2 => Part.none := by rfl

/-- Membership characterization for `Weihrauch.Representation.bool`. -/
@[simp, grind =]
theorem mem_bool_iff {p : ℕ → ℕ} {b : Bool} :
    b ∈ bool p ↔ (b = false ∧ p 0 = 0) ∨ (b = true ∧ p 0 = 1) := by
  rw [bool_apply_def]
  rcases h : p 0 with _ | _ | n <;> cases b <;> simp

/-- Every Boolean is computable under `Weihrauch.Representation.bool`. -/
theorem isComputablePoint_bool (b : Bool) : bool.IsComputablePoint b := by
  cases b
  · exact ⟨fun _ ↦ 0, Computable.const 0, by simp⟩
  · exact ⟨fun _ ↦ 1, Computable.const 1, by simp⟩

/-- Partial representation of Cantor space $\mathbb{N} \to \mathrm{Bool}$ restricting Baire
streams to $\{0, 1\}$-valued streams and mapping $n \mapsto (p(n) = 1)$. -/
def cantor : Representation (ℕ → Bool) where
  toPFun p := ⟨∀ n : ℕ, p n ≤ 1, fun _ n ↦ decide (p n = 1)⟩
  surjective x :=
    ⟨fun n ↦ (x n).toNat,
      ⟨fun n ↦ by dsimp only; cases x n <;> decide,
        funext fun n ↦ by simp⟩⟩

/-- Definitional evaluation formula for `Weihrauch.Representation.cantor`. -/
theorem cantor_apply_def (p : ℕ → ℕ) :
    cantor p = ⟨∀ n : ℕ, p n ≤ 1, fun _ n ↦ decide (p n = 1)⟩ := by rfl

/-- Domain characterization for `Weihrauch.Representation.cantor`. -/
@[simp, grind =]
theorem dom_cantor_iff {p : ℕ → ℕ} :
    (cantor p).Dom ↔ ∀ n : ℕ, p n ≤ 1 := Iff.rfl

/-- Membership characterization for `Weihrauch.Representation.cantor`. -/
@[simp, grind =]
theorem mem_cantor_iff {p : ℕ → ℕ} {x : ℕ → Bool} :
    x ∈ cantor p ↔
      (∀ n : ℕ, p n ≤ 1) ∧ x = fun n ↦ decide (p n = 1) := by
  rw [cantor_apply_def, Part.mem_mk_iff]
  exact ⟨fun ⟨h, hx⟩ ↦ ⟨h, hx.symm⟩, fun ⟨h, hx⟩ ↦ ⟨h, hx.symm⟩⟩

end Weihrauch.Representation

/-! ### Computability of canonical constructors and structural maps -/

namespace Computability

open Weihrauch

section Constructions

private lemma eq_lift_of_isRealizer_idBaire {f : (ℕ → ℕ) → (ℕ → ℕ)}
    {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hreal : IsRealizer Representation.idBaire Representation.idBaire
      (f : (ℕ → ℕ) →. (ℕ → ℕ)) F) :
    F = (f : (ℕ → ℕ) →. (ℕ → ℕ)) :=
  PFun.ext fun p q ↦ by
    obtain ⟨q', hq', hqq'⟩ := hreal (Part.mem_some p) (Part.mem_some (f p))
    rw [Representation.idBaire_apply, Part.mem_some_iff] at hqq'
    rw [← hqq'] at hq'
    exact ⟨fun hqp ↦ Part.mem_some_iff.mpr (Part.mem_unique hqp hq'),
      fun hq ↦ (Part.mem_some_iff.mp hq).symm ▸ hq'⟩

/-- For a total map `f : (ℕ → ℕ) → (ℕ → ℕ)`, `(idBaire, idBaire)`-continuity coincides with
Type-2 continuity. -/
theorem isContinuousMap_idBaire_lift_iff {f : (ℕ → ℕ) → (ℕ → ℕ)} :
    IsContinuousMap Representation.idBaire Representation.idBaire (f : (ℕ → ℕ) →. (ℕ → ℕ)) ↔
      IsType2Continuous (f : (ℕ → ℕ) →. (ℕ → ℕ)) := by
  refine ⟨fun ⟨F, hF, hreal⟩ ↦ eq_lift_of_isRealizer_idBaire hreal ▸ hF,
    fun hf ↦ ⟨f, hf, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩⟩
  rw [Representation.idBaire_apply, Part.mem_some_iff] at hxp
  exact ⟨f p, Part.mem_some (f p), hxp ▸ Part.mem_some (f p)⟩

/-- For a total map `f : (ℕ → ℕ) → (ℕ → ℕ)`, `(idBaire, idBaire)`-computability coincides with
Type-2 computability. -/
theorem isComputableMap_idBaire_lift_iff {f : (ℕ → ℕ) → (ℕ → ℕ)} :
    IsComputableMap Representation.idBaire Representation.idBaire (f : (ℕ → ℕ) →. (ℕ → ℕ)) ↔
      IsType2Computable (f : (ℕ → ℕ) →. (ℕ → ℕ)) := by
  refine ⟨fun ⟨F, hF, hreal⟩ ↦ eq_lift_of_isRealizer_idBaire hreal ▸ hF,
    fun hf ↦ ⟨f, hf, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩⟩
  rw [Representation.idBaire_apply, Part.mem_some_iff] at hxp
  exact ⟨f p, Part.mem_some (f p), hxp ▸ Part.mem_some (f p)⟩

/-- Any computable function between denumerable types is computable with respect to
`Weihrauch.Representation.ofDenumerable`. -/
theorem isComputableMap_ofDenumerable {α β : Type*} [Denumerable α] [Denumerable β]
    {f : α → β} (hf : Computable f) :
    IsComputableMap (Representation.ofDenumerable α) (Representation.ofDenumerable β)
      (f : α →. β) := by
  let ψ : ℕ → ℕ → ℕ := fun n _ ↦ Encodable.encode (f (Denumerable.ofNat α n))
  have hψ : Computable₂ ψ :=
    ((Computable.encode.comp (hf.comp (Computable.ofNat α))).comp Computable.fst).to₂
  refine ⟨fun p ↦ Part.some (ψ (p 0)), isType2Computable_apply_zero hψ,
    isRealizer_lift_iff.mpr fun p a ha ↦ ?_⟩
  rw [Representation.ofDenumerable_apply, Part.mem_some_iff] at ha
  exact ha ▸ ⟨ψ (p 0), Part.mem_some _, by simp [ψ]⟩

/-- First projection `Prod.fst` is computable on `Weihrauch.Representation.prod`. -/
theorem isComputableMap_fst {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsComputableMap (δX.prod δY) δX ((Prod.fst : X × Y → X) : X × Y →. X) :=
  ⟨fun p ↦ Part.some (fstStream p), isType2Computable_fstStream,
    isRealizer_lift_iff.mpr fun p _ hz ↦
      ⟨fstStream p, Part.mem_some _,
        fstStream_eq_evenSubseq.symm ▸ (Representation.mem_prod_iff.mp hz).1⟩⟩

/-- Second projection `Prod.snd` is computable on `Weihrauch.Representation.prod`. -/
theorem isComputableMap_snd {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsComputableMap (δX.prod δY) δY ((Prod.snd : X × Y → Y) : X × Y →. Y) :=
  ⟨fun p ↦ Part.some (sndStream p), isType2Computable_sndStream,
    isRealizer_lift_iff.mpr fun p _ hz ↦
      ⟨sndStream p, Part.mem_some _,
        sndStream_eq_oddSubseq.symm ▸ (Representation.mem_prod_iff.mp hz).2⟩⟩

/-- Pairing two computable total maps into `Weihrauch.Representation.prod` is computable. -/
theorem IsComputableMap.prodMk_total {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {f : Z → X} {g : Z → Y}
    (hf : IsComputableMap δZ δX (f : Z →. X)) (hg : IsComputableMap δZ δY (g : Z →. Y)) :
    IsComputableMap δZ (δX.prod δY) ((fun z : Z ↦ (f z, g z)) : Z →. X × Y) := by
  obtain ⟨F, hF, hrF⟩ := hf; obtain ⟨G, hG, hrG⟩ := hg
  refine ⟨fun p ↦ (F p).bind fun q₁ ↦ (G p).map fun q₂ ↦ pairStream q₁ q₂, hF.pair hG,
    isRealizer_lift_iff.mpr fun p z hzp ↦ ?_⟩
  obtain ⟨q₁, hq₁, hfx⟩ := isRealizer_lift_iff.mp hrF hzp
  obtain ⟨q₂, hq₂, hgy⟩ := isRealizer_lift_iff.mp hrG hzp
  refine ⟨pairStream q₁ q₂, Part.mem_bind_iff.mpr ⟨q₁, hq₁, Part.mem_map _ hq₂⟩, ?_⟩
  simp [hfx, hgy]

/-- Left coproduct injection `Sum.inl` is computable into `Weihrauch.Representation.sum`. -/
theorem isComputableMap_inl {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsComputableMap δX (δX.sum δY) ((Sum.inl : X → X ⊕ Y) : X →. X ⊕ Y) :=
  ⟨fun p ↦ Part.some (prependTag 0 p), isType2Computable_prependTag 0,
    isRealizer_lift_iff.mpr fun p _ hxp ↦ ⟨prependTag 0 p, Part.mem_some _, by simp [hxp]⟩⟩

/-- Right coproduct injection `Sum.inr` is computable into `Weihrauch.Representation.sum`. -/
theorem isComputableMap_inr {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsComputableMap δY (δX.sum δY) ((Sum.inr : Y → X ⊕ Y) : Y →. X ⊕ Y) :=
  ⟨fun p ↦ Part.some (prependTag 1 p), isType2Computable_prependTag 1,
    isRealizer_lift_iff.mpr fun p _ hyp ↦ ⟨prependTag 1 p, Part.mem_some _, by simp [hyp]⟩⟩

/-- Coordinate evaluation at index `k` is computable on `Weihrauch.Representation.piNat`. -/
theorem isComputableMap_eval {X : ℕ → Type*} (δ : ∀ k : ℕ, Representation (X k)) (k : ℕ) :
    IsComputableMap (Representation.piNat δ) (δ k)
      ((fun x : ∀ i : ℕ, X i ↦ x k) : (∀ i : ℕ, X i) →. X k) :=
  ⟨fun p ↦ Part.some (untupleStream p k), isType2Computable_untupleStream k,
    isRealizer_lift_iff.mpr fun p _ hxp ↦
      ⟨untupleStream p k, Part.mem_some _,
        untupleStream_eq_unpairSeq.symm ▸ (Representation.mem_piNat_iff.mp hxp) k⟩⟩

/-- Constant diagonal embedding `x ↦ fun _ ↦ x` into `Weihrauch.Representation.seqRep` is
computable. -/
theorem isComputableMap_const_seqRep {X : Type*} (δ : Representation X) :
    IsComputableMap δ δ.seqRep ((fun x : X ↦ fun _ : ℕ ↦ x) : X →. (ℕ → X)) :=
  ⟨fun p ↦ Part.some (tupleStream fun _ ↦ p), isType2Computable_diagTuple,
    isRealizer_lift_iff.mpr fun p _ hxp ↦ ⟨tupleStream fun _ ↦ p, Part.mem_some _, by simp [hxp]⟩⟩

/-- Subtype coercion `Subtype.val` is computable from `δ.subtype P` to `δ`. -/
theorem isComputableMap_subtypeVal {X : Type*} (δ : Representation X) (P : X → Prop) :
    IsComputableMap (δ.subtype P) δ ((Subtype.val : {x : X // P x} → X) : {x : X // P x} →. X) :=
  ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun p _ hsp ↦
      ⟨p, Part.mem_some p, Representation.mem_subtype_iff.mp hsp⟩⟩

/-- A sequence `seq : ℕ → Y` is `(Representation.natRep, δY)`-computable if and only if there
exists a binary computable stream family `ψ : ℕ → ℕ → ℕ` such that `ψ k` is a `δY`-name of
`seq k` for every `k : ℕ`. -/
theorem isComputableMap_natRep_iff {Y : Type*} {δY : Representation Y} {seq : ℕ → Y} :
    IsComputableMap Representation.natRep δY (seq : ℕ →. Y) ↔
      ∃ ψ : ℕ → ℕ → ℕ, Computable₂ ψ ∧ ∀ k : ℕ, seq k ∈ δY (ψ k) := by
  refine ⟨?_, fun ⟨ψ, hψ, hmem⟩ ↦ ?_⟩
  · rintro ⟨F, hF, hreal⟩
    have hreal' := isRealizer_lift_iff.mp hreal
    have hdom : ∀ k : ℕ, (F (fun _ ↦ k)).Dom := fun k ↦ by
      obtain ⟨q, hq, -⟩ := hreal' (p := fun _ ↦ k) (Part.mem_some k)
      exact Part.dom_iff_mem.mpr ⟨q, hq⟩
    obtain ⟨ψ, hψ, hψmem⟩ := hF.exists_computable₂_mem_const hdom
    refine ⟨ψ, hψ, fun k ↦ ?_⟩
    obtain ⟨q, hq, hseq⟩ := hreal' (p := fun _ ↦ k) (Part.mem_some k)
    exact Part.mem_unique (hψmem k) hq ▸ hseq
  · refine ⟨fun p ↦ Part.some (ψ (p 0)), isType2Computable_apply_zero hψ,
      isRealizer_lift_iff.mpr fun p k hk ↦ ?_⟩
    rw [Representation.natRep_apply, Part.mem_some_iff] at hk
    exact ⟨ψ (p 0), Part.mem_some _, hk.symm ▸ hmem (p 0)⟩

end Constructions

/-! ### Non-vacuity and non-tautology separation witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `Representation.IsComputablePoint` on Baire space. -/
theorem exists_isComputablePoint_idBaire :
    ∃ p : ℕ → ℕ, Representation.idBaire.IsComputablePoint p :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, Computable.const 0, Part.mem_some _⟩

/-- Negative non-tautology witness for `Representation.IsComputablePoint` on Baire space. -/
theorem exists_not_isComputablePoint_idBaire :
    ∃ p : ℕ → ℕ, ¬ Representation.idBaire.IsComputablePoint p := by
  obtain ⟨q, hq⟩ := exists_not_computable_stream
  exact ⟨q, fun h ↦ hq (Representation.isComputablePoint_idBaire_iff.mp h)⟩

/-- Positive non-vacuity witness for `IsContinuousMap` on Baire space. -/
theorem exists_isContinuousMap_idBaire :
    ∃ f : (ℕ → ℕ) →. (ℕ → ℕ), IsContinuousMap Representation.idBaire Representation.idBaire f :=
  ⟨PFun.id (ℕ → ℕ), IsContinuousMap.id Representation.idBaire⟩

/-- Negative non-tautology witness for `IsContinuousMap` on Baire space. -/
theorem exists_not_isContinuousMap_idBaire :
    ∃ f : (ℕ → ℕ) →. (ℕ → ℕ),
      ¬ IsContinuousMap Representation.idBaire Representation.idBaire f := by
  obtain ⟨f, hf⟩ := exists_total_not_isType2Continuous
  exact ⟨f, fun h ↦ hf (isContinuousMap_idBaire_lift_iff.mp h)⟩

/-- Positive non-vacuity witness for `IsComputableMap` on Baire space. -/
theorem exists_isComputableMap_idBaire :
    ∃ f : (ℕ → ℕ) →. (ℕ → ℕ), IsComputableMap Representation.idBaire Representation.idBaire f :=
  ⟨PFun.id (ℕ → ℕ), IsComputableMap.id Representation.idBaire⟩

/-- Negative non-tautology witness: there exists a represented continuous map on Baire space that
is not represented computable. -/
theorem exists_not_isComputableMap_idBaire :
    ∃ f : (ℕ → ℕ) →. (ℕ → ℕ),
      IsContinuousMap Representation.idBaire Representation.idBaire f ∧
        ¬ IsComputableMap Representation.idBaire Representation.idBaire f := by
  obtain ⟨f, hcont, hcomp⟩ := exists_total_isType2Continuous_and_not_isType2Computable
  exact ⟨f, isContinuousMap_idBaire_lift_iff.mpr hcont,
    fun h ↦ hcomp (isComputableMap_idBaire_lift_iff.mp h)⟩

/-- Positive non-vacuity witness: there exist two distinct representations of `ℕ` that are
computably equivalent. -/
theorem exists_computablyEquiv_ne :
    ∃ δ₁ δ₂ : Representation ℕ, δ₁ ≠ δ₂ ∧ δ₁.ComputablyEquiv δ₂ := by
  let δ₂ : Representation ℕ := ⟨fun p ↦ Part.some (p 1), fun n ↦ ⟨fun _ ↦ n, Part.mem_some n⟩⟩
  refine ⟨Representation.natRep, δ₂, fun heq ↦ ?_, ⟨?_, ?_⟩⟩
  · have hmem := (Representation.ext_mem_iff.mp heq (prependTag 0 (fun _ ↦ 1)) 0).mp (by simp)
    simp [δ₂] at hmem
  · exact ⟨fun p ↦ Part.some (prependTag 0 p), isType2Computable_prependTag 0,
      isRealizer_lift_iff.mpr fun p n hn ↦
        ⟨prependTag 0 p, Part.mem_some _, by simpa [δ₂] using hn⟩⟩
  · exact ⟨fun p ↦ Part.some (tailStream p), isType2Computable_tailStream,
      isRealizer_lift_iff.mpr fun p n hn ↦
        ⟨tailStream p, Part.mem_some _, by simpa [δ₂] using hn⟩⟩

/-- Negative non-tautology witness: there exist two representations of Baire space that are not
computably equivalent. -/
theorem exists_not_computablyEquiv :
    ∃ δ₁ δ₂ : Representation (ℕ → ℕ), ¬ δ₁.ComputablyEquiv δ₂ := by
  obtain ⟨q, hq⟩ := exists_not_computable_stream
  let δ₂ : Representation (ℕ → ℕ) :=
    { toPFun := fun p ↦ match p 0 with
        | 0 => Part.some q
        | _ + 1 => Part.some (tailStream p)
      surjective := fun x ↦ ⟨prependTag 1 x, by simp⟩ }
  refine ⟨Representation.idBaire, δ₂, fun heqv ↦ hq ?_⟩
  have hcp₂ : δ₂.IsComputablePoint q := ⟨fun _ ↦ 0, Computable.const 0, Part.mem_some q⟩
  exact Representation.isComputablePoint_idBaire_iff.mp (heqv.symm.isComputablePoint_iff.mp hcp₂)

end Witnesses

end Computability
