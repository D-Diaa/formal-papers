module

public import PaperLib.GroupTheory.Semigroup.BiorderedSet
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.RegularStarFriendliness

import PaperLib.GroupTheory.Semigroup.GrahamHoughton
import Mathlib.Algebra.BigOperators.Fin

/-!
# Free Idempotent-Generated and Free Projection-Generated Semigroups

The free idempotent-generated semigroup $\mathrm{IG}(E)$ of a semigroup $S$, its universal
property, functoriality on biordered sets, a proof under standard Lean axioms of the $(IG2)$
Green-class
correspondence on $R_{x_{e_0}}$, the free projection-generated semigroup $\mathrm{PG}(P)$ of a
regular $*$-semigroup together with its `RegularStarSemigroup` structure and $(PG1)$–$(PG4)$
Green-class and maximal-subgroup correspondences, and the presentation isomorphism
$\mathrm{IG}(E) / \langle x_p x_q = x_{p q} \rangle \simeq^* \mathrm{PG}(P)$ with $(PG5)$–$(PG6)$.

## Main declarations

- `Semigroup.idempotentGenRels`, `Semigroup.FreeIdempotentSemigroup`, `Semigroup.igMk`,
  `Semigroup.igOf`, `Semigroup.FreeIdempotentSemigroup.lift`, `Semigroup.igProjHom`,
  `Semigroup.BiorderHom.toIGMulHom`, `Semigroup.BiorderEquiv.toIGMulEquiv`.
- `Semigroup.igOf_mul_igOf_greenR_and_greenL`, `Semigroup.exists_greenL_igOf_of_greenR`,
  `Semigroup.greenL_iff_igProjHom_of_greenR`.
- `Semigroup.projGenRels`, `Semigroup.FreeProjectionSemigroup`, `Semigroup.pgMk`,
  `Semigroup.pgOf`, `Semigroup.FreeProjectionSemigroup.lift`, `Semigroup.pgProjHom`,
  `Semigroup.FreeProjectionSemigroup.instRegularStarSemigroup`,
  `Semigroup.projections_freeProjectionSemigroup`, `Semigroup.pgOf_injective`,
  `Semigroup.greenR_iff_pgProjHom`, `Semigroup.greenL_iff_pgProjHom`,
  `Semigroup.greenH_iff_pgProjHom`, `Semigroup.greenD_iff_pgProjHom_closure`,
  `Semigroup.pgProjHomMaximalSubgroup_surjective`.
- `Semigroup.pgFromIGRels`, `Semigroup.FreeProjectionFromIG`,
  `Semigroup.freeProjectionSemigroupMulEquivFromIG`, `Semigroup.igToPGHom`,
  `Semigroup.igToPGHom_surjective`, `Semigroup.igToPGHomMaximalSubgroup_surjective`.
- `Semigroup.exists_nontrivial_freeIdempotent_and_freeProjection_witnesses`.
-/

@[expose] public section

universe u v

namespace Semigroup

/-! ### 1. The Free Idempotent-Generated Semigroup $\mathrm{IG}(E)$ -/

section FreeIdempotentSemigroup

/-- The defining relations of $\mathrm{IG}(E(S))$: pairs $(x_e x_f, x_{e f})$ for every basic
pair $(e, f)$ in `IdempotentPoset S`. -/
def idempotentGenRels (S : Type u) [Semigroup S] :
    Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S)) :=
  {r | ∃ (e f : IdempotentPoset S) (h : IsBasicPair e f),
    r = (FreeSemigroup.of e * FreeSemigroup.of f,
      FreeSemigroup.of ⟨e.val * f.val, h.isIdempotentElem_mul⟩)}

lemma idempotentGenRels_def (S : Type u) [Semigroup S] :
    idempotentGenRels S = {r | ∃ (e f : IdempotentPoset S) (h : IsBasicPair e f),
      r = (FreeSemigroup.of e * FreeSemigroup.of f,
        FreeSemigroup.of ⟨e.val * f.val, h.isIdempotentElem_mul⟩)} := rfl

@[simp, grind =] theorem mem_idempotentGenRels_iff {S : Type u} [Semigroup S]
    {u₁ u₂ : FreeSemigroup (IdempotentPoset S)} :
    (u₁, u₂) ∈ idempotentGenRels S ↔ ∃ (e f : IdempotentPoset S) (h : IsBasicPair e f),
      u₁ = FreeSemigroup.of e * FreeSemigroup.of f ∧
        u₂ = FreeSemigroup.of ⟨e.val * f.val, h.isIdempotentElem_mul⟩ := by
  simp only [idempotentGenRels_def, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The free idempotent-generated semigroup $\mathrm{IG}(E(S))$ of a semigroup $S$. -/
def FreeIdempotentSemigroup (S : Type u) [Semigroup S] : Type u :=
  PresentedSemigroup (idempotentGenRels S)

lemma freeIdempotentSemigroup_def (S : Type u) [Semigroup S] :
    FreeIdempotentSemigroup S = PresentedSemigroup (idempotentGenRels S) := rfl

/-- Semigroup instance on `FreeIdempotentSemigroup S`. -/
instance FreeIdempotentSemigroup.instSemigroup (S : Type u) [Semigroup S] :
    Semigroup (FreeIdempotentSemigroup S) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (idempotentGenRels S))

/-- Canonical quotient homomorphism `FreeSemigroup (IdempotentPoset S) →ₙ*
FreeIdempotentSemigroup S`. -/
def igMk {S : Type u} [Semigroup S] :
    FreeSemigroup (IdempotentPoset S) →ₙ* FreeIdempotentSemigroup S :=
  PresentedSemigroup.mk (idempotentGenRels S)

lemma igMk_def {S : Type u} [Semigroup S] :
    (igMk : FreeSemigroup (IdempotentPoset S) →ₙ* FreeIdempotentSemigroup S) =
      PresentedSemigroup.mk (idempotentGenRels S) := rfl

/-- Surjectivity of `igMk`. -/
theorem surjective_igMk {S : Type u} [Semigroup S] :
    Function.Surjective (igMk : FreeSemigroup (IdempotentPoset S) → FreeIdempotentSemigroup S) :=
  PresentedSemigroup.surjective_mk (idempotentGenRels S)

/-- Induction on `FreeIdempotentSemigroup S` via word representatives. -/
@[elab_as_elim, induction_eliminator]
protected theorem FreeIdempotentSemigroup.inductionOn {S : Type u} [Semigroup S]
    {C : FreeIdempotentSemigroup S → Prop} (a : FreeIdempotentSemigroup S)
    (h : ∀ w : FreeSemigroup (IdempotentPoset S), C (igMk w)) : C a :=
  PresentedSemigroup.inductionOn (idempotentGenRels S) a h

/-- The canonical generator $x_e$ in `FreeIdempotentSemigroup S` for `e : IdempotentPoset S`. -/
def igOf {S : Type u} [Semigroup S] (e : IdempotentPoset S) : FreeIdempotentSemigroup S :=
  PresentedSemigroup.of (idempotentGenRels S) e

lemma igOf_def {S : Type u} [Semigroup S] (e : IdempotentPoset S) :
    igOf e = PresentedSemigroup.of (idempotentGenRels S) e := rfl

@[simp, grind =] lemma igMk_of {S : Type u} [Semigroup S] (e : IdempotentPoset S) :
    igMk (FreeSemigroup.of e) = igOf e := rfl

/-- Extensionality for semigroup homomorphisms out of `FreeIdempotentSemigroup S`. -/
@[ext] theorem FreeIdempotentSemigroup.ext {S : Type u} [Semigroup S] {T : Type v} [Semigroup T]
    {φ ψ : FreeIdempotentSemigroup S →ₙ* T}
    (h : ∀ e : IdempotentPoset S, φ (igOf e) = ψ (igOf e)) : φ = ψ :=
  PresentedSemigroup.ext h

section IGAPI

variable {S : Type u} [Semigroup S]

/-- For every basic pair $(e, f)$, $x_e x_f = x_{e f}$ in `FreeIdempotentSemigroup S`. -/
theorem igOf_mul_igOf_of_isBasicPair {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    igOf e * igOf f = igOf ⟨e.val * f.val, h.isIdempotentElem_mul⟩ :=
  PresentedSemigroup.mk_eq_mk_of_mem (mem_idempotentGenRels_iff.mpr ⟨e, f, h, rfl, rfl⟩)

/-- Every generator `igOf e` is idempotent in `FreeIdempotentSemigroup S`. -/
theorem igOf_isIdempotentElem (e : IdempotentPoset S) : IsIdempotentElem (igOf e) := by
  change igOf e * igOf e = igOf e
  rw [igOf_mul_igOf_of_isBasicPair (IsBasicPair.refl e)]
  exact congrArg igOf (IdempotentPoset.ext e.isIdempotent.eq)

/-- Left biorder absorption: if `BiorderL e f`, then `igOf e * igOf f = igOf e`. -/
theorem igOf_mul_igOf_of_biorderL {e f : IdempotentPoset S} (h : BiorderL e f) :
    igOf e * igOf f = igOf e := by
  rw [igOf_mul_igOf_of_isBasicPair h.isBasicPair]
  exact congrArg igOf (IdempotentPoset.ext h.mul_eq_left)

/-- Right biorder absorption: if `BiorderR e f`, then `igOf f * igOf e = igOf e`. -/
theorem igOf_mul_igOf_of_biorderR {e f : IdempotentPoset S} (h : BiorderR e f) :
    igOf f * igOf e = igOf e := by
  rw [igOf_mul_igOf_of_isBasicPair h.isBasicPair.symm]
  exact congrArg igOf (IdempotentPoset.ext h.mul_eq_right)

/-- If $e \mathrel{\mathcal{R}} f$ in $S$, then $x_e x_f = x_f$ and $x_f x_e = x_e$ in
$\mathrm{IG}(E(S))$. -/
theorem igOf_mul_igOf_of_greenR {e f : IdempotentPoset S} (h : GreenR e.val f.val) :
    igOf e * igOf f = igOf f ∧ igOf f * igOf e = igOf e :=
  ⟨igOf_mul_igOf_of_biorderR (biorderR_iff_greenRLE.mpr h.2),
    igOf_mul_igOf_of_biorderR (biorderR_iff_greenRLE.mpr h.1)⟩

/-- If $e \mathrel{\mathcal{L}} f$ in $S$, then $x_e x_f = x_e$ and $x_f x_e = x_f$ in
$\mathrm{IG}(E(S))$. -/
theorem igOf_mul_igOf_of_greenL {e f : IdempotentPoset S} (h : GreenL e.val f.val) :
    igOf e * igOf f = igOf e ∧ igOf f * igOf e = igOf f :=
  ⟨igOf_mul_igOf_of_biorderL (biorderL_iff_greenLLE.mpr h.1),
    igOf_mul_igOf_of_biorderL (biorderL_iff_greenLLE.mpr h.2)⟩

/-- Universal property of `FreeIdempotentSemigroup S`: any map `f : IdempotentPoset S → T`
respecting basic products lifts uniquely to a semigroup homomorphism. -/
def FreeIdempotentSemigroup.lift {T : Type v} [Semigroup T] (f : IdempotentPoset S → T)
    (hf : ∀ (e f' : IdempotentPoset S) (h : IsBasicPair e f'),
      f e * f f' = f ⟨e.val * f'.val, h.isIdempotentElem_mul⟩) :
    FreeIdempotentSemigroup S →ₙ* T :=
  PresentedSemigroup.lift f fun _ _ huv ↦ by
    obtain ⟨e, f', h, rfl, rfl⟩ := mem_idempotentGenRels_iff.mp huv
    simpa only [map_mul, FreeSemigroup.lift_of] using hf e f' h

@[simp, grind =] theorem FreeIdempotentSemigroup.lift_igOf {T : Type v} [Semigroup T]
    (f : IdempotentPoset S → T)
    (hf : ∀ (e f' : IdempotentPoset S) (h : IsBasicPair e f'),
      f e * f f' = f ⟨e.val * f'.val, h.isIdempotentElem_mul⟩)
    (e : IdempotentPoset S) : FreeIdempotentSemigroup.lift f hf (igOf e) = f e := rfl

/-- The natural projection homomorphism $\pi : \mathrm{IG}(E(S)) \to_{\mathrm{n}*} S$ sending
$x_e \mapsto e$. -/
def igProjHom : FreeIdempotentSemigroup S →ₙ* S :=
  FreeIdempotentSemigroup.lift (fun e ↦ e.val) fun _ _ _ ↦ rfl

@[simp, grind =] theorem igProjHom_igOf (e : IdempotentPoset S) : igProjHom (igOf e) = e.val := rfl

/-- When $S$ is generated by its idempotents, `Semigroup.igProjHom` is surjective. -/
theorem igProjHom_surjective_of_idempotentGenerated
    (hGen : Subsemigroup.closure {e : S | IsIdempotentElem e} = ⊤) :
    Function.Surjective (igProjHom (S := S)) := by
  intro s
  have hs : s ∈ Subsemigroup.closure {e : S | IsIdempotentElem e} := hGen ▸ Subsemigroup.mem_top s
  induction hs using Subsemigroup.closure_induction with
  | mem x hx => exact ⟨igOf ⟨x, hx⟩, rfl⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨ax, hax⟩ := ihx; obtain ⟨ay, hay⟩ := ihy
    exact ⟨ax * ay, by rw [map_mul, hax, hay]⟩

/-- Two generators $x_e, x_f \in \mathrm{IG}(E(S))$ are $\mathcal{R}$-related if and only if
$e \mathrel{\mathcal{R}} f$ in $S$. -/
theorem greenR_igOf_iff {e f : IdempotentPoset S} :
    GreenR (igOf e) (igOf f) ↔ GreenR e.val f.val := by
  refine ⟨fun h ↦ by simpa only [igProjHom_igOf] using h.map igProjHom, fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := igOf_mul_igOf_of_greenR h
  exact ⟨⟨igOf e, by rw [← WithOne.coe_mul, h2]⟩, ⟨igOf f, by rw [← WithOne.coe_mul, h1]⟩⟩

/-- Two generators $x_e, x_f \in \mathrm{IG}(E(S))$ are $\mathcal{L}$-related if and only if
$e \mathrel{\mathcal{L}} f$ in $S$. -/
theorem greenL_igOf_iff {e f : IdempotentPoset S} :
    GreenL (igOf e) (igOf f) ↔ GreenL e.val f.val := by
  refine ⟨fun h ↦ by simpa only [igProjHom_igOf] using h.map igProjHom, fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := igOf_mul_igOf_of_greenL h
  exact ⟨⟨igOf e, by rw [← WithOne.coe_mul, h1]⟩, ⟨igOf f, by rw [← WithOne.coe_mul, h2]⟩⟩

end IGAPI

section BiorderFunctoriality

variable {S₁ : Type u} {S₂ : Type v} [Semigroup S₁] [Semigroup S₂]

/-- A biorder morphism $\varphi : E(S_1) \to E(S_2)$ induces a semigroup homomorphism
$\mathrm{IG}(E(S_1)) \to_{\mathrm{n}*} \mathrm{IG}(E(S_2))$. -/
noncomputable def BiorderHom.toIGMulHom
    (φ : BiorderHom (IdempotentPoset S₁) (IdempotentPoset S₂)) :
    FreeIdempotentSemigroup S₁ →ₙ* FreeIdempotentSemigroup S₂ :=
  FreeIdempotentSemigroup.lift (fun e ↦ igOf (φ e)) fun e f h ↦ by
    have hmul : biorderMul? e f = some ⟨e.val * f.val, h.isIdempotentElem_mul⟩ :=
      IdempotentPoset.biorderMul?_eq_some_iff.mpr ⟨h, rfl⟩
    obtain ⟨h', hval⟩ := IdempotentPoset.biorderMul?_eq_some_iff.mp (φ.map_biorderMul? hmul)
    rw [igOf_mul_igOf_of_isBasicPair h']; exact congrArg igOf (IdempotentPoset.ext hval.symm)

@[simp, grind =] theorem BiorderHom.toIGMulHom_igOf
    (φ : BiorderHom (IdempotentPoset S₁) (IdempotentPoset S₂)) (e : IdempotentPoset S₁) :
    φ.toIGMulHom (igOf e) = igOf (φ e) := rfl

/-- A biorder isomorphism $\varphi : E(S_1) \simeq E(S_2)$ induces a semigroup isomorphism
$\mathrm{IG}(E(S_1)) \simeq^* \mathrm{IG}(E(S_2))$. -/
noncomputable def BiorderEquiv.toIGMulEquiv
    (φ : BiorderEquiv (IdempotentPoset S₁) (IdempotentPoset S₂)) :
    FreeIdempotentSemigroup S₁ ≃* FreeIdempotentSemigroup S₂ :=
  MulHom.toMulEquiv φ.toBiorderHom.toIGMulHom φ.symm.toBiorderHom.toIGMulHom
    (FreeIdempotentSemigroup.ext fun e ↦ congrArg igOf (φ.symm_apply_apply e))
    (FreeIdempotentSemigroup.ext fun f ↦ congrArg igOf (φ.apply_symm_apply f))

@[simp, grind =] theorem BiorderEquiv.toIGMulEquiv_igOf
    (φ : BiorderEquiv (IdempotentPoset S₁) (IdempotentPoset S₂)) (e : IdempotentPoset S₁) :
    φ.toIGMulEquiv (igOf e) = igOf (φ e) := rfl

@[simp, grind =] theorem BiorderEquiv.toIGMulEquiv_symm_igOf
    (φ : BiorderEquiv (IdempotentPoset S₁) (IdempotentPoset S₂)) (f : IdempotentPoset S₂) :
    φ.toIGMulEquiv.symm (igOf f) = igOf (φ.symm f) := rfl

end BiorderFunctoriality

end FreeIdempotentSemigroup

/-! ### 2. standard Lean axioms $(IG2)$ Green-Class Correspondence on $R_{x_{e_0}}$ -/

section IG2Correspondence

variable {S : Type u} [Semigroup S]

/-- Two-element Green-class lemma in $\mathrm{IG}(E(S))$: if $e, f, g' \in E(S)$ and $x \in S$
satisfy $(e f) x = e$ and $x (e f) = g'$, then $x_e x_f \mathrel{\mathcal{R}} x_e$ and
$x_e x_f \mathrel{\mathcal{L}} x_{g'}$ in $\mathrm{IG}(E(S))$. -/
theorem igOf_mul_igOf_greenR_and_greenL {e f g' : IdempotentPoset S} {x : S}
    (hx1 : e.val * f.val * x = e.val) (hx2 : x * (e.val * f.val) = g'.val) :
    GreenR (igOf e * igOf f) (igOf e) ∧ GreenL (igOf e * igOf f) (igOf g') := by
  have hh_idem : IsIdempotentElem (f.val * x * e.val) := by
    change (f.val * x * e.val) * (f.val * x * e.val) = f.val * x * e.val
    rw [mul_assoc (f.val * x), ← mul_assoc e.val (f.val * x), ← mul_assoc e.val f.val x, hx1,
      mul_assoc, ← mul_assoc, e.isIdempotent.eq]
  let h₀ : IdempotentPoset S := ⟨f.val * x * e.val, hh_idem⟩
  have hL_he : BiorderL h₀ e := biorderL_iff.mpr (by
    change f.val * x * e.val = f.val * x * e.val * e.val
    rw [mul_assoc (f.val * x), e.isIdempotent.eq])
  have hL_eh : BiorderL e h₀ := biorderL_iff.mpr (by
    change e.val = e.val * (f.val * x * e.val)
    rw [← mul_assoc, ← mul_assoc, hx1, e.isIdempotent.eq])
  have hR_hf : BiorderR h₀ f := biorderR_iff.mpr (by
    change f.val * x * e.val = f.val * (f.val * x * e.val)
    rw [← mul_assoc f.val, ← mul_assoc f.val, f.isIdempotent.eq])
  let k₀ : IdempotentPoset S := ⟨h₀.val * f.val, hR_hf.isBasicPair.isIdempotentElem_mul⟩
  have hk₀_eq : igOf h₀ * igOf f = igOf k₀ := igOf_mul_igOf_of_isBasicPair hR_hf.isBasicPair
  have hL_kg : BiorderL k₀ g' := biorderL_iff.mpr (by
    change h₀.val * f.val = h₀.val * f.val * g'.val; rw [← hx2]
    calc f.val * x * e.val * f.val = f.val * x * (e.val * e.val) * f.val := by
          rw [e.isIdempotent.eq]
      _ = f.val * x * (e.val * f.val * x * e.val) * f.val := by rw [hx1]
      _ = f.val * x * e.val * f.val * (x * (e.val * f.val)) := by simp only [mul_assoc])
  have hL_gk : BiorderL g' k₀ := biorderL_iff.mpr (by
    change g'.val = g'.val * (h₀.val * f.val); rw [← hx2]
    calc x * (e.val * f.val) = x * (e.val * e.val) * f.val := by rw [e.isIdempotent.eq, mul_assoc]
      _ = x * ((e.val * f.val * x) * e.val) * f.val := by rw [hx1]
      _ = x * (e.val * (f.val * f.val) * x * e.val) * f.val := by rw [f.isIdempotent.eq]
      _ = x * (e.val * f.val) * (f.val * x * e.val * f.val) := by simp only [mul_assoc])
  refine ⟨⟨⟨igOf f, (WithOne.coe_mul _ _).symm⟩, ⟨igOf h₀, ?_⟩⟩,
      ⟨⟨igOf e * igOf k₀, ?_⟩, ⟨igOf g' * igOf h₀, ?_⟩⟩⟩
  · rw [← WithOne.coe_mul, mul_assoc, igOf_mul_igOf_of_biorderR hR_hf,
      igOf_mul_igOf_of_biorderL hL_eh]
  · rw [← WithOne.coe_mul]; apply WithOne.coe_inj.mpr; dsimp only
    rw [mul_assoc (igOf e), igOf_mul_igOf_of_biorderL hL_kg, ← hk₀_eq,
      ← mul_assoc (igOf e), igOf_mul_igOf_of_biorderL hL_eh]
  · rw [← WithOne.coe_mul]; apply WithOne.coe_inj.mpr; dsimp only
    rw [mul_assoc (igOf g'), ← mul_assoc (igOf h₀),
      igOf_mul_igOf_of_biorderL hL_he, hk₀_eq, igOf_mul_igOf_of_biorderL hL_gk]

private lemma exists_greenL_igOf_mul (e f : IdempotentPoset S)
    (hR : GreenR (igOf e * igOf f) (igOf e)) :
    ∃ g : IdempotentPoset S, GreenD g.val e.val ∧ GreenL (igOf e * igOf f) (igOf g) := by
  have hR_ef : GreenR (e.val * f.val) e.val := by
    simpa only [map_mul, igProjHom_igOf] using hR.map igProjHom
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_of_greenD_of_isIdempotentElem e.isIdempotent
    (hR_ef.greenD.trans (GreenD.refl e.val))
  obtain ⟨u, hu⟩ := hR_ef.2
  have h_efz : ∃ z : S, e.val * f.val * z = e.val := by
    cases u with
    | one => rw [mul_one, WithOne.coe_inj] at hu; exact ⟨e.val, by rw [hu, e.isIdempotent.eq]⟩
    | coe z => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact ⟨z, hu⟩
  obtain ⟨z, hz⟩ := h_efz
  let x := y * e.val
  have hx1 : e.val * f.val * x = e.val := by
    calc e.val * f.val * (y * e.val) = e.val * f.val * y * (e.val * f.val * z) := by
          rw [← mul_assoc, hz]
      _ = ((e.val * f.val) * y * (e.val * f.val)) * z := by simp only [mul_assoc]
      _ = e.val := by rw [hy.eq, hz]
  have hg_idem : IsIdempotentElem (x * (e.val * f.val)) := by
    have hxy : x * (e.val * f.val) = y * (e.val * f.val) := by
      dsimp [x]; rw [mul_assoc, ← mul_assoc e.val, e.isIdempotent.eq]
    rw [hxy]; change (y * (e.val * f.val)) * (y * (e.val * f.val)) = y * (e.val * f.val)
    rw [mul_assoc y, ← mul_assoc (e.val * f.val), hy.eq]
  let g : IdempotentPoset S := ⟨x * (e.val * f.val), hg_idem⟩
  obtain ⟨_, hL⟩ := igOf_mul_igOf_greenR_and_greenL (e := e) (f := f) (g' := g) hx1 rfl
  have hL_g : GreenL g.val (e.val * f.val) :=
    ⟨⟨x, (WithOne.coe_mul _ _).symm⟩, ⟨e.val * f.val, by
      rw [← WithOne.coe_mul]; apply WithOne.coe_inj.mpr
      change (e.val * f.val) * (x * (e.val * f.val)) = e.val * f.val
      rw [← mul_assoc, hx1, ← mul_assoc, e.isIdempotent.eq]⟩⟩
  exact ⟨g, hL_g.greenD.trans hR_ef.greenD, hL⟩

private lemma exists_greenL_igOf_of_prefix (e₀ : IdempotentPoset S)
    (w : FreeSemigroup (IdempotentPoset S)) :
    GreenR (igOf e₀ * igMk w) (igOf e₀) →
      ∃ g : IdempotentPoset S,
        GreenD g.val e₀.val ∧ GreenL (e₀.val * igProjHom (igMk w)) g.val ∧
          GreenL (igOf e₀ * igMk w) (igOf g) := by
  have hrev : ∀ v : FreeSemigroup (IdempotentPoset S),
      GreenR (igOf e₀ * igMk v.reverse) (igOf e₀) →
        ∃ g : IdempotentPoset S,
          GreenD g.val e₀.val ∧ GreenL (e₀.val * igProjHom (igMk v.reverse)) g.val ∧
            GreenL (igOf e₀ * igMk v.reverse) (igOf g) := by
    intro v
    induction v using FreeSemigroup.recOnMul with
    | ih1 f =>
      intro hR; rw [FreeSemigroup.reverse_of, igMk_of] at hR ⊢
      obtain ⟨g, hD, hL⟩ := exists_greenL_igOf_mul e₀ f hR
      exact ⟨g, hD, by simpa only [map_mul, igProjHom_igOf] using hL.map igProjHom, hL⟩
    | ih2 f u _ ihu =>
      intro hR
      rw [FreeSemigroup.reverse_mul, FreeSemigroup.reverse_of, map_mul, igMk_of, ← mul_assoc]
        at hR ⊢
      set p := igOf e₀ * igMk u.reverse
      have hRp : GreenR p (igOf e₀) :=
        ⟨⟨igMk u.reverse, (WithOne.coe_mul _ _).symm⟩, hR.2.trans (greenRLE_mul_right p (igOf f))⟩
      obtain ⟨e, heD, _, hpL⟩ := ihu hRp
      have hR_ef : GreenR (igOf e * igOf f) (igOf e) := by
        obtain ⟨v, hv⟩ := (hRp.trans hR.symm).1; obtain ⟨s, hs⟩ := hpL.2
        refine ⟨⟨igOf f, (WithOne.coe_mul _ _).symm⟩, ⟨v, ?_⟩⟩
        calc ((igOf e * igOf f : FreeIdempotentSemigroup S) : WithOne _) * v =
              s * (((p * igOf f : FreeIdempotentSemigroup S) : WithOne _) * v) := by
                rw [WithOne.coe_mul, ← hs, WithOne.coe_mul p (igOf f)]; simp only [mul_assoc]
          _ = (igOf e : WithOne _) := by rw [hv, hs]
      obtain ⟨g, hgD, hgL⟩ := exists_greenL_igOf_mul e f hR_ef
      have hL_pg : GreenL (p * igOf f) (igOf g) := (hpL.mul_right (igOf f)).trans hgL
      exact ⟨g, hgD.trans heD,
        by simpa only [p, map_mul, igProjHom_igOf, mul_assoc] using hL_pg.map igProjHom, hL_pg⟩
  simpa only [FreeSemigroup.reverse_reverse] using hrev w.reverse

/-- standard Lean axioms $(IG2)$ Green-class correspondence on $R_{x_{e_0}}$: every $a \in
\mathrm{IG}(E(S))$
with $a \mathrel{\mathcal{R}} x_{e_0}$ is $\mathcal{L}$-related to $x_g$ for some idempotent
$g \in D_{e_0}$ with $\pi(a) \mathrel{\mathcal{L}} g$ in $S$. -/
theorem exists_greenL_igOf_of_greenR {e₀ : IdempotentPoset S} {a : FreeIdempotentSemigroup S}
    (ha : GreenR a (igOf e₀)) :
    ∃ g : IdempotentPoset S,
      GreenD g.val e₀.val ∧ GreenL (igProjHom a) g.val ∧ GreenL a (igOf g) := by
  induction a using FreeIdempotentSemigroup.inductionOn with
  | h w =>
    have hmul : igOf e₀ * igMk w = igMk w :=
      (igOf_isIdempotentElem e₀).mul_eq_right_of_greenRLE ha.1
    rw [← hmul] at ha ⊢
    obtain ⟨g, hD, hL_proj, hL_ig⟩ := exists_greenL_igOf_of_prefix e₀ w ha
    exact ⟨g, hD, by simpa only [map_mul, igProjHom_igOf] using hL_proj, hL_ig⟩

/-- Within the $\mathcal{R}$-class $R_{x_{e_0}}$ of $\mathrm{IG}(E(S))$, two elements are
$\mathcal{L}$-related in $\mathrm{IG}(E(S))$ if and only if their projections are
$\mathcal{L}$-related in $S$. -/
theorem greenL_iff_igProjHom_of_greenR {e₀ : IdempotentPoset S}
    {a b : FreeIdempotentSemigroup S} (ha : GreenR a (igOf e₀)) (hb : GreenR b (igOf e₀)) :
    GreenL a b ↔ GreenL (igProjHom a) (igProjHom b) := by
  refine ⟨fun h ↦ h.map igProjHom, fun h ↦ ?_⟩
  obtain ⟨ga, _, ha_proj, ha_ig⟩ := exists_greenL_igOf_of_greenR ha
  obtain ⟨gb, _, hb_proj, hb_ig⟩ := exists_greenL_igOf_of_greenR hb
  exact ha_ig.trans ((greenL_igOf_iff.mpr (ha_proj.symm.trans (h.trans hb_proj))).trans hb_ig.symm)

end IG2Correspondence

/-! ### 3. The Free Projection-Generated Semigroup $\mathrm{PG}(P)$ -/

section FreeProjectionSemigroup

/-- The defining relations of $\mathrm{PG}(P(S))$ for a regular $*$-semigroup $S$:
$x_p^2 = x_p$, $(x_p x_q)^2 = x_p x_q$, and $x_p x_q x_p = x_{p q p}$ for $p, q \in P(S)$. -/
def projGenRels (S : Type u) [RegularStarSemigroup S] :
    Set (FreeSemigroup (RegularStarSemigroup.projections S) ×
      FreeSemigroup (RegularStarSemigroup.projections S)) :=
  {r | (∃ p : RegularStarSemigroup.projections S,
        r = (FreeSemigroup.of p * FreeSemigroup.of p, FreeSemigroup.of p)) ∨
      (∃ p q : RegularStarSemigroup.projections S,
        r = ((FreeSemigroup.of p * FreeSemigroup.of q) *
          (FreeSemigroup.of p * FreeSemigroup.of q),
          FreeSemigroup.of p * FreeSemigroup.of q)) ∨
      (∃ p q : RegularStarSemigroup.projections S,
        r = (FreeSemigroup.of p * FreeSemigroup.of q * FreeSemigroup.of p,
          FreeSemigroup.of (RegularStarSemigroup.projConj p q)))}

lemma projGenRels_def (S : Type u) [RegularStarSemigroup S] :
    projGenRels S =
      {r | (∃ p : RegularStarSemigroup.projections S,
            r = (FreeSemigroup.of p * FreeSemigroup.of p, FreeSemigroup.of p)) ∨
          (∃ p q : RegularStarSemigroup.projections S,
            r = ((FreeSemigroup.of p * FreeSemigroup.of q) *
              (FreeSemigroup.of p * FreeSemigroup.of q),
              FreeSemigroup.of p * FreeSemigroup.of q)) ∨
          (∃ p q : RegularStarSemigroup.projections S,
            r = (FreeSemigroup.of p * FreeSemigroup.of q * FreeSemigroup.of p,
              FreeSemigroup.of (RegularStarSemigroup.projConj p q)))} := rfl

@[simp, grind =] theorem mem_projGenRels_iff {S : Type u} [RegularStarSemigroup S]
    {u₁ u₂ : FreeSemigroup (RegularStarSemigroup.projections S)} :
    (u₁, u₂) ∈ projGenRels S ↔
      (∃ p : RegularStarSemigroup.projections S,
        u₁ = FreeSemigroup.of p * FreeSemigroup.of p ∧ u₂ = FreeSemigroup.of p) ∨
      (∃ p q : RegularStarSemigroup.projections S,
        u₁ = (FreeSemigroup.of p * FreeSemigroup.of q) *
          (FreeSemigroup.of p * FreeSemigroup.of q) ∧
          u₂ = FreeSemigroup.of p * FreeSemigroup.of q) ∨
      (∃ p q : RegularStarSemigroup.projections S,
        u₁ = FreeSemigroup.of p * FreeSemigroup.of q * FreeSemigroup.of p ∧
          u₂ = FreeSemigroup.of (RegularStarSemigroup.projConj p q)) := by
  simp only [projGenRels_def, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The free projection-generated semigroup $\mathrm{PG}(P(S))$ of a regular $*$-semigroup $S$. -/
def FreeProjectionSemigroup (S : Type u) [RegularStarSemigroup S] : Type u :=
  PresentedSemigroup (projGenRels S)

lemma freeProjectionSemigroup_def (S : Type u) [RegularStarSemigroup S] :
    FreeProjectionSemigroup S = PresentedSemigroup (projGenRels S) := rfl

/-- Semigroup instance on `FreeProjectionSemigroup S`. -/
instance FreeProjectionSemigroup.instSemigroup (S : Type u) [RegularStarSemigroup S] :
    Semigroup (FreeProjectionSemigroup S) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (projGenRels S))

/-- Canonical quotient homomorphism `FreeSemigroup (projections S) →ₙ*
FreeProjectionSemigroup S`. -/
def pgMk {S : Type u} [RegularStarSemigroup S] :
    FreeSemigroup (RegularStarSemigroup.projections S) →ₙ* FreeProjectionSemigroup S :=
  PresentedSemigroup.mk (projGenRels S)

lemma pgMk_def {S : Type u} [RegularStarSemigroup S] :
    (pgMk : FreeSemigroup (RegularStarSemigroup.projections S) →ₙ* FreeProjectionSemigroup S) =
      PresentedSemigroup.mk (projGenRels S) := rfl

/-- Surjectivity of `pgMk`. -/
theorem surjective_pgMk {S : Type u} [RegularStarSemigroup S] :
    Function.Surjective
      (pgMk : FreeSemigroup (RegularStarSemigroup.projections S) → FreeProjectionSemigroup S) :=
  PresentedSemigroup.surjective_mk (projGenRels S)

/-- Induction on `FreeProjectionSemigroup S` via word representatives. -/
@[elab_as_elim, induction_eliminator]
protected theorem FreeProjectionSemigroup.inductionOn {S : Type u} [RegularStarSemigroup S]
    {C : FreeProjectionSemigroup S → Prop} (a : FreeProjectionSemigroup S)
    (h : ∀ w : FreeSemigroup (RegularStarSemigroup.projections S), C (pgMk w)) : C a :=
  PresentedSemigroup.inductionOn (projGenRels S) a h

/-- The canonical generator $x_p$ in `FreeProjectionSemigroup S` for `p : projections S`. -/
def pgOf {S : Type u} [RegularStarSemigroup S] (p : RegularStarSemigroup.projections S) :
    FreeProjectionSemigroup S :=
  PresentedSemigroup.of (projGenRels S) p

lemma pgOf_def {S : Type u} [RegularStarSemigroup S] (p : RegularStarSemigroup.projections S) :
    pgOf p = PresentedSemigroup.of (projGenRels S) p := rfl

@[simp, grind =] lemma pgMk_of {S : Type u} [RegularStarSemigroup S]
    (p : RegularStarSemigroup.projections S) : pgMk (FreeSemigroup.of p) = pgOf p := rfl

/-- Extensionality for semigroup homomorphisms out of `FreeProjectionSemigroup S`. -/
@[ext] theorem FreeProjectionSemigroup.ext {S : Type u} [RegularStarSemigroup S]
    {T : Type v} [Semigroup T] {φ ψ : FreeProjectionSemigroup S →ₙ* T}
    (h : ∀ p : RegularStarSemigroup.projections S, φ (pgOf p) = ψ (pgOf p)) : φ = ψ :=
  PresentedSemigroup.ext h

section PGAPI

variable {S : Type u} [RegularStarSemigroup S]

/-- Every generator `pgOf p` is idempotent in `FreeProjectionSemigroup S`. -/
theorem pgOf_isIdempotentElem (p : RegularStarSemigroup.projections S) :
    IsIdempotentElem (pgOf p) :=
  PresentedSemigroup.mk_eq_mk_of_mem (mem_projGenRels_iff.mpr (Or.inl ⟨p, rfl, rfl⟩))

/-- Binary products of generators `pgOf p * pgOf q` are idempotent in
`FreeProjectionSemigroup S`. -/
theorem pgOf_mul_isIdempotentElem (p q : RegularStarSemigroup.projections S) :
    IsIdempotentElem (pgOf p * pgOf q) :=
  PresentedSemigroup.mk_eq_mk_of_mem (mem_projGenRels_iff.mpr (Or.inr (Or.inl ⟨p, q, rfl, rfl⟩)))

/-- The conjugation relation $x_p x_q x_p = x_{p q p}$ in `FreeProjectionSemigroup S`. -/
theorem pgOf_mul_pgOf_mul_pgOf (p q : RegularStarSemigroup.projections S) :
    pgOf p * pgOf q * pgOf p = pgOf (RegularStarSemigroup.projConj p q) :=
  PresentedSemigroup.mk_eq_mk_of_mem (mem_projGenRels_iff.mpr (Or.inr (Or.inr ⟨p, q, rfl, rfl⟩)))

/-- Universal property of `FreeProjectionSemigroup S`: any map `f : projections S → T` respecting
the three projection-algebra families lifts uniquely to a semigroup homomorphism. -/
def pgLift {T : Type v} [Semigroup T] (f : RegularStarSemigroup.projections S → T)
    (h1 : ∀ p, f p * f p = f p) (h2 : ∀ p q, (f p * f q) * (f p * f q) = f p * f q)
    (h3 : ∀ p q, f p * f q * f p = f (RegularStarSemigroup.projConj p q)) :
    FreeProjectionSemigroup S →ₙ* T :=
  PresentedSemigroup.lift f fun _ _ huv ↦ by
    rcases mem_projGenRels_iff.mp huv with ⟨p, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩
    · simpa only [map_mul, FreeSemigroup.lift_of] using h1 p
    · simpa only [map_mul, FreeSemigroup.lift_of] using h2 p q
    · simpa only [map_mul, FreeSemigroup.lift_of] using h3 p q

@[simp, grind =] theorem pgLift_pgOf {T : Type v} [Semigroup T]
    (f : RegularStarSemigroup.projections S → T)
    (h1 : ∀ p, f p * f p = f p) (h2 : ∀ p q, (f p * f q) * (f p * f q) = f p * f q)
    (h3 : ∀ p q, f p * f q * f p = f (RegularStarSemigroup.projConj p q))
    (p : RegularStarSemigroup.projections S) : pgLift f h1 h2 h3 (pgOf p) = f p := rfl

/-- The natural projection homomorphism $\pi : \mathrm{PG}(P(S)) \to_{\mathrm{n}*} S$ sending
$x_p \mapsto p$. -/
def pgProjHom : FreeProjectionSemigroup S →ₙ* S :=
  pgLift (fun p ↦ p.1) (fun p ↦ p.2.1)
    (fun p q ↦ (RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2).eq)
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem pgProjHom_pgOf (p : RegularStarSemigroup.projections S) :
    pgProjHom (pgOf p) = p.1 := rfl

/-- The anti-homomorphism `PG(P(S)) →ₙ* PG(P(S))ᵐᵒᵖ` inducing the star involution. -/
def pgStarOp : FreeProjectionSemigroup S →ₙ* (FreeProjectionSemigroup S)ᵐᵒᵖ :=
  pgLift (fun p ↦ MulOpposite.op (pgOf p))
    (fun p ↦ by rw [← MulOpposite.op_mul, (pgOf_isIdempotentElem p).eq])
    (fun p q ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, (pgOf_mul_isIdempotentElem q p).eq])
    (fun p q ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, pgOf_mul_pgOf_mul_pgOf])

@[simp, grind =] theorem pgStarOp_pgOf (p : RegularStarSemigroup.projections S) :
    pgStarOp (pgOf p) = MulOpposite.op (pgOf p) := rfl

/-- `StarMul` structure on `FreeProjectionSemigroup S` reversing words of projections. -/
instance FreeProjectionSemigroup.instStarMul : StarMul (FreeProjectionSemigroup S) where
  star a := MulOpposite.unop (pgStarOp a)
  star_involutive a := by
    induction a using FreeProjectionSemigroup.inductionOn with
    | h w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 p => rfl
      | ih2 p u _ ihu =>
        change MulOpposite.unop (pgStarOp (MulOpposite.unop (pgStarOp (pgOf p * pgMk u)))) =
          pgOf p * pgMk u
        rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
        exact congrArg₂ (· * ·) rfl ihu
  star_mul a b := by rw [map_mul, MulOpposite.unop_mul]

@[simp, grind =] theorem star_pgOf (p : RegularStarSemigroup.projections S) :
    star (pgOf p) = pgOf p := rfl

lemma pg_star_mul_and_regular (a : FreeProjectionSemigroup S) :
    (∃ q : RegularStarSemigroup.projections S, star a * a = pgOf q) ∧ a * star a * a = a := by
  induction a using FreeProjectionSemigroup.inductionOn with
  | h w =>
    have hrev : ∀ v : FreeSemigroup (RegularStarSemigroup.projections S),
        (∃ q : RegularStarSemigroup.projections S,
          star (pgMk v.reverse) * pgMk v.reverse = pgOf q) ∧
          pgMk v.reverse * star (pgMk v.reverse) * pgMk v.reverse = pgMk v.reverse := by
      intro v
      induction v using FreeSemigroup.recOnMul with
      | ih1 p =>
        rw [FreeSemigroup.reverse_of, pgMk_of, star_pgOf]
        exact ⟨⟨p, (pgOf_isIdempotentElem p).eq⟩,
          by rw [(pgOf_isIdempotentElem p).eq, (pgOf_isIdempotentElem p).eq]⟩
      | ih2 r u _ ihu =>
        rw [FreeSemigroup.reverse_mul, FreeSemigroup.reverse_of, map_mul, pgMk_of]
        obtain ⟨⟨q, hq⟩, hreg⟩ := ihu
        set x := pgMk u.reverse
        have hx : x * pgOf q = x := by rw [← hq, ← mul_assoc, hreg]
        refine ⟨⟨RegularStarSemigroup.projConj r q, ?_⟩, ?_⟩
        · rw [star_mul, star_pgOf, mul_assoc (pgOf r), ← mul_assoc (star x), hq,
            ← mul_assoc (pgOf r), pgOf_mul_pgOf_mul_pgOf]
        · calc (x * pgOf r) * star (x * pgOf r) * (x * pgOf r) =
                x * (pgOf r * pgOf r) * (star x * x) * pgOf r := by
                  rw [star_mul, star_pgOf]; simp only [mul_assoc]
            _ = (x * pgOf q) * pgOf r * pgOf q * pgOf r := by
                  rw [(pgOf_isIdempotentElem r).eq, hq, hx]
            _ = x * ((pgOf q * pgOf r) * (pgOf q * pgOf r)) := by simp only [mul_assoc]
            _ = (x * pgOf q) * pgOf r := by
                  rw [(pgOf_mul_isIdempotentElem q r).eq]; simp only [mul_assoc]
            _ = x * pgOf r := by rw [hx]
    simpa only [FreeSemigroup.reverse_reverse] using hrev w.reverse

/-- `FreeProjectionSemigroup S` is a regular $*$-semigroup. -/
instance FreeProjectionSemigroup.instRegularStarSemigroup :
    RegularStarSemigroup (FreeProjectionSemigroup S) where
  mul_star_mul_self a := (pg_star_mul_and_regular a).2

@[simp, grind =] theorem pgProjHom_star (a : FreeProjectionSemigroup S) :
    pgProjHom (star a) = star (pgProjHom a) := by
  induction a using FreeProjectionSemigroup.inductionOn with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p => rw [pgMk_of, star_pgOf, pgProjHom_pgOf, p.2.2]
    | ih2 p u _ ihu =>
      rw [map_mul, pgMk_of, star_mul, star_pgOf, map_mul, map_mul, star_mul, pgProjHom_pgOf,
        p.2.2, ihu]

/-- Every generator `pgOf p` is a projection in `FreeProjectionSemigroup S`. -/
theorem pgOf_mem_projections (p : RegularStarSemigroup.projections S) :
    pgOf p ∈ RegularStarSemigroup.projections (FreeProjectionSemigroup S) :=
  ⟨pgOf_isIdempotentElem p, star_pgOf p⟩

/-- `(PG2)`: the projections of `FreeProjectionSemigroup S` are precisely the generators
`pgOf p`. -/
theorem projections_freeProjectionSemigroup :
    RegularStarSemigroup.projections (FreeProjectionSemigroup S) = Set.range (pgOf (S := S)) := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ pgOf_mem_projections p⟩
  obtain ⟨q, hq⟩ := (pg_star_mul_and_regular a).1
  exact ⟨q, by rw [← hq, ha.2, ha.1]⟩

/-- `(PG2)`: `pgOf` is injective on `RegularStarSemigroup.projections S`. -/
theorem pgOf_injective : Function.Injective (pgOf (S := S)) := fun _ _ h ↦
  Subtype.ext (by simpa only [pgProjHom_pgOf] using congrArg pgProjHom h)

/-- `pgOf` preserves the projection-algebra operation `RegularStarSemigroup.projConj`. -/
theorem pgOf_projConj (p q : RegularStarSemigroup.projections S) :
    pgOf (RegularStarSemigroup.projConj p q) =
      RegularStarSemigroup.projConj ⟨pgOf p, pgOf_mem_projections p⟩
        ⟨pgOf q, pgOf_mem_projections q⟩ := by
  rw [RegularStarSemigroup.coe_projConj, pgOf_mul_pgOf_mul_pgOf]

private lemma eq_iff_pgProjHom_eq_of_mem_projections {x y : FreeProjectionSemigroup S}
    (hx : x ∈ RegularStarSemigroup.projections (FreeProjectionSemigroup S))
    (hy : y ∈ RegularStarSemigroup.projections (FreeProjectionSemigroup S)) :
    x = y ↔ pgProjHom x = pgProjHom y := by
  obtain ⟨px, rfl⟩ : x ∈ Set.range (pgOf (S := S)) :=
    projections_freeProjectionSemigroup (S := S) ▸ hx
  obtain ⟨py, rfl⟩ : y ∈ Set.range (pgOf (S := S)) :=
    projections_freeProjectionSemigroup (S := S) ▸ hy
  exact ⟨congrArg pgProjHom, fun h ↦ congrArg pgOf (Subtype.ext
    (by simpa only [pgProjHom_pgOf] using h))⟩

/-- `(PG3)`: `pgProjHom` preserves and reflects Green's $\mathcal{R}$-relation. -/
theorem greenR_iff_pgProjHom {a b : FreeProjectionSemigroup S} :
    GreenR a b ↔ GreenR (pgProjHom a) (pgProjHom b) := by
  rw [RegularStarSemigroup.greenR_iff_mul_star_eq (a := a) (b := b),
    RegularStarSemigroup.greenR_iff_mul_star_eq (a := pgProjHom a) (b := pgProjHom b),
    ← pgProjHom_star a, ← pgProjHom_star b, ← map_mul pgProjHom a, ← map_mul pgProjHom b]
  exact eq_iff_pgProjHom_eq_of_mem_projections
    (RegularStarSemigroup.mul_star_self_mem_projections a)
    (RegularStarSemigroup.mul_star_self_mem_projections b)

/-- `(PG3)`: `pgProjHom` preserves and reflects Green's $\mathcal{L}$-relation. -/
theorem greenL_iff_pgProjHom {a b : FreeProjectionSemigroup S} :
    GreenL a b ↔ GreenL (pgProjHom a) (pgProjHom b) := by
  rw [RegularStarSemigroup.greenL_iff_star_mul_eq (a := a) (b := b),
    RegularStarSemigroup.greenL_iff_star_mul_eq (a := pgProjHom a) (b := pgProjHom b),
    ← pgProjHom_star a, ← pgProjHom_star b, ← map_mul pgProjHom (star a),
    ← map_mul pgProjHom (star b)]
  exact eq_iff_pgProjHom_eq_of_mem_projections
    (RegularStarSemigroup.star_mul_self_mem_projections a)
    (RegularStarSemigroup.star_mul_self_mem_projections b)

/-- `(PG3)`: `pgProjHom` preserves and reflects Green's $\mathcal{H}$-relation. -/
theorem greenH_iff_pgProjHom {a b : FreeProjectionSemigroup S} :
    GreenH a b ↔ GreenH (pgProjHom a) (pgProjHom b) := by
  rw [greenH_iff, greenH_iff, greenL_iff_pgProjHom, greenR_iff_pgProjHom]

/-- `(PG1)`: the image of `pgProjHom` is the subsemigroup $\langle P(S) \rangle$ generated by the
projections of $S$. -/
theorem range_pgProjHom_eq_closure_projections :
    Set.range (pgProjHom (S := S)) = Subsemigroup.closure (RegularStarSemigroup.projections S) := by
  ext s; refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    induction a using FreeProjectionSemigroup.inductionOn with
    | h w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 p => rw [pgMk_of, pgProjHom_pgOf]; exact Subsemigroup.subset_closure p.2
      | ih2 p u _ ihu =>
        rw [map_mul, map_mul, pgMk_of, pgProjHom_pgOf]
        exact (Subsemigroup.closure _).mul_mem (Subsemigroup.subset_closure p.2) ihu
  · induction hs using Subsemigroup.closure_induction with
    | mem p hp => exact ⟨pgOf ⟨p, hp⟩, rfl⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨ax, rfl⟩ := ihx; obtain ⟨ay, rfl⟩ := ihy; exact ⟨ax * ay, map_mul pgProjHom ax ay⟩

/-- Every element in the image of `pgProjHom` lies in `Subsemigroup.closure (projections S)`. -/
theorem pgProjHom_mem_closure_projections (a : FreeProjectionSemigroup S) :
    pgProjHom a ∈ Subsemigroup.closure (RegularStarSemigroup.projections S) := by
  rw [← SetLike.mem_coe, ← range_pgProjHom_eq_closure_projections]; exact Set.mem_range_self a

/-- In a regular $*$-semigroup, the subsemigroup generated by the projections coincides with the
subsemigroup generated by all idempotents. -/
theorem subsemigroupClosure_projections_eq_idempotents :
    Subsemigroup.closure (RegularStarSemigroup.projections S) =
      Subsemigroup.closure {e : S | IsIdempotentElem e} := by
  refine le_antisymm (Subsemigroup.closure_mono fun p hp ↦ hp.1)
    (Subsemigroup.closure_le.mpr fun e he ↦ ?_)
  rw [← RegularStarSemigroup.mul_star_mul_star_mul_of_isIdempotentElem he]
  exact (Subsemigroup.closure _).mul_mem
    (Subsemigroup.subset_closure (RegularStarSemigroup.mul_star_self_mem_projections e))
    (Subsemigroup.subset_closure (RegularStarSemigroup.star_mul_self_mem_projections e))

/-- `(PG3)` for $\mathcal{D}$ on $\langle P(S) \rangle$: two elements of `FreeProjectionSemigroup S`
are $\mathcal{D}$-related if and only if their projections are $\mathcal{D}$-related in
`Subsemigroup.closure (RegularStarSemigroup.projections S)`. -/
theorem greenD_iff_pgProjHom_closure {a b : FreeProjectionSemigroup S} :
    GreenD a b ↔
      GreenD
        (⟨pgProjHom a, pgProjHom_mem_closure_projections a⟩ :
          Subsemigroup.closure (RegularStarSemigroup.projections S))
        ⟨pgProjHom b, pgProjHom_mem_closure_projections b⟩ := by
  let P := Subsemigroup.closure (RegularStarSemigroup.projections S)
  let π : FreeProjectionSemigroup S →ₙ* P :=
    ⟨fun x ↦ ⟨pgProjHom x, pgProjHom_mem_closure_projections x⟩,
      fun x y ↦ Subtype.ext (map_mul pgProjHom x y)⟩
  let incl : P →ₙ* S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  refine ⟨fun h ↦ h.map π, fun ⟨c, hac, hcb⟩ ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : FreeProjectionSemigroup S, pgProjHom c₀ = c.1 := by
    rw [← Set.mem_range, range_pgProjHom_eq_closure_projections]; exact c.2
  have hL : GreenL (pgProjHom a) (pgProjHom c₀) := by
    have hL' := hac.map incl; change GreenL (pgProjHom a) c.1 at hL'; rwa [← hc₀] at hL'
  have hR : GreenR (pgProjHom c₀) (pgProjHom b) := by
    have hR' := hcb.map incl; change GreenR c.1 (pgProjHom b) at hR'; rwa [← hc₀] at hR'
  exact ⟨c₀, greenL_iff_pgProjHom.mpr hL, greenR_iff_pgProjHom.mpr hR⟩

/-- `(PG3)` for $\mathcal{D}$ when $S$ is projection-generated: `pgProjHom` preserves and reflects
Green's $\mathcal{D}$-relation. -/
theorem greenD_iff_pgProjHom_of_closure_eq_top
    (hGen : Subsemigroup.closure (RegularStarSemigroup.projections S) = ⊤)
    {a b : FreeProjectionSemigroup S} :
    GreenD a b ↔ GreenD (pgProjHom a) (pgProjHom b) := by
  refine ⟨fun h ↦ h.map pgProjHom, fun ⟨c, hac, hcb⟩ ↦ ?_⟩
  obtain ⟨c₀, rfl⟩ : c ∈ Set.range (pgProjHom (S := S)) := by
    rw [range_pgProjHom_eq_closure_projections, hGen]; exact Subsemigroup.mem_top c
  exact ⟨c₀, greenL_iff_pgProjHom.mpr hac, greenR_iff_pgProjHom.mpr hcb⟩

/-- Induced group homomorphism on maximal subgroups from `pgProjHom`. -/
def pgProjHomMaximalSubgroup (p : RegularStarSemigroup.projections S) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p, pgOf_isIdempotentElem p⟩ →*
      IdempotentPoset.MaximalSubgroup ⟨p.1, p.2.1⟩ where
  toFun x := ⟨pgProjHom x.val, by
    simpa only [mem_greenHClass_iff, pgProjHom_pgOf] using x.mem.map pgProjHom⟩
  map_one' := IdempotentPoset.MaximalSubgroup.ext rfl
  map_mul' x y := IdempotentPoset.MaximalSubgroup.ext (map_mul pgProjHom x.val y.val)

@[simp, grind =] theorem pgProjHomMaximalSubgroup_val (p : RegularStarSemigroup.projections S)
    (x : IdempotentPoset.MaximalSubgroup ⟨pgOf p, pgOf_isIdempotentElem p⟩) :
    (pgProjHomMaximalSubgroup p x).val = pgProjHom x.val := rfl

/-- `(PG4)`: every element of $H_p \cap \langle P(S) \rangle$ lifts along
`pgProjHomMaximalSubgroup`. -/
theorem pgProjHomMaximalSubgroup_surjective_of_mem (p : RegularStarSemigroup.projections S)
    (y : IdempotentPoset.MaximalSubgroup ⟨p.1, p.2.1⟩)
    (hy : y.val ∈ Subsemigroup.closure (RegularStarSemigroup.projections S)) :
    ∃ x : IdempotentPoset.MaximalSubgroup ⟨pgOf p, pgOf_isIdempotentElem p⟩,
      pgProjHomMaximalSubgroup p x = y := by
  obtain ⟨a, ha⟩ : y.val ∈ Set.range (pgProjHom (S := S)) :=
    range_pgProjHom_eq_closure_projections (S := S) ▸ hy
  have haH : a ∈ greenHClass (pgOf p) := by
    rw [mem_greenHClass_iff, greenH_iff_pgProjHom, ha, pgProjHom_pgOf]; exact y.mem
  exact ⟨⟨a, haH⟩, IdempotentPoset.MaximalSubgroup.ext ha⟩

/-- `(PG4)` when $S$ is projection-generated: `pgProjHomMaximalSubgroup` is surjective. -/
theorem pgProjHomMaximalSubgroup_surjective
    (hGen : Subsemigroup.closure (RegularStarSemigroup.projections S) = ⊤)
    (p : RegularStarSemigroup.projections S) :
    Function.Surjective (pgProjHomMaximalSubgroup p) := fun y ↦
  pgProjHomMaximalSubgroup_surjective_of_mem p y (hGen ▸ Subsemigroup.mem_top y.val)

end PGAPI

end FreeProjectionSemigroup

/-! ### 4. Presentation Equivalence $\mathrm{PG}(P) \simeq^* \mathrm{IG}(E) / (x_p x_q = x_{pq})$ -/

section PresentationEquivalence

/-- Defining relations of $\mathrm{PG}(P)$ as a quotient of $\mathrm{IG}(E)$: basic-pair relations
together with $x_p x_q = x_{p q}$ for all projections $p, q \in P(S)$. -/
def pgFromIGRels (S : Type u) [RegularStarSemigroup S] :
    Set (FreeSemigroup (IdempotentPoset S) × FreeSemigroup (IdempotentPoset S)) :=
  idempotentGenRels S ∪
    {r | ∃ p q : RegularStarSemigroup.projections S,
      r = (FreeSemigroup.of ⟨p.1, p.2.1⟩ * FreeSemigroup.of ⟨q.1, q.2.1⟩,
        FreeSemigroup.of ⟨p.1 * q.1,
          RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩)}

lemma pgFromIGRels_def (S : Type u) [RegularStarSemigroup S] :
    pgFromIGRels S = idempotentGenRels S ∪
      {r | ∃ p q : RegularStarSemigroup.projections S,
        r = (FreeSemigroup.of ⟨p.1, p.2.1⟩ * FreeSemigroup.of ⟨q.1, q.2.1⟩,
          FreeSemigroup.of ⟨p.1 * q.1,
            RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩)} := rfl

@[simp, grind =] theorem mem_pgFromIGRels_iff {S : Type u} [RegularStarSemigroup S]
    {u₁ u₂ : FreeSemigroup (IdempotentPoset S)} :
    (u₁, u₂) ∈ pgFromIGRels S ↔
      (u₁, u₂) ∈ idempotentGenRels S ∨
        ∃ p q : RegularStarSemigroup.projections S,
          u₁ = FreeSemigroup.of ⟨p.1, p.2.1⟩ * FreeSemigroup.of ⟨q.1, q.2.1⟩ ∧
            u₂ = FreeSemigroup.of ⟨p.1 * q.1,
              RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩ := by
  simp only [pgFromIGRels_def, Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- Presentation of $\mathrm{PG}(P)$ on the idempotent alphabet $E(S)$. -/
def FreeProjectionFromIG (S : Type u) [RegularStarSemigroup S] : Type u :=
  PresentedSemigroup (pgFromIGRels S)

/-- Semigroup instance on `FreeProjectionFromIG S`. -/
instance FreeProjectionFromIG.instSemigroup (S : Type u) [RegularStarSemigroup S] :
    Semigroup (FreeProjectionFromIG S) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (pgFromIGRels S))

variable {S : Type u} [RegularStarSemigroup S]

/-- Canonical generator $x_e$ in `FreeProjectionFromIG S`. -/
def pgFromIGOf (e : IdempotentPoset S) : FreeProjectionFromIG S :=
  PresentedSemigroup.of (pgFromIGRels S) e

/-- Extensionality for semigroup homomorphisms out of `FreeProjectionFromIG S`. -/
@[ext] theorem FreeProjectionFromIG.ext {T : Type v} [Semigroup T]
    {φ ψ : FreeProjectionFromIG S →ₙ* T}
    (h : ∀ e : IdempotentPoset S, φ (pgFromIGOf e) = ψ (pgFromIGOf e)) : φ = ψ :=
  PresentedSemigroup.ext h

/-- Two idempotents in `FreeProjectionSemigroup S` with the same image under `pgProjHom` are
equal. -/
theorem eq_of_isIdempotentElem_of_pgProjHom_eq {a b : FreeProjectionSemigroup S}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (h : pgProjHom a = pgProjHom b) :
    a = b :=
  eq_of_mem_greenHClass_of_isIdempotentElem hb
    (mem_greenHClass_iff.mpr (greenH_iff_pgProjHom.mpr (h ▸ GreenH.refl (pgProjHom b)))) ha

/-- Canonical friendly projection pair product $x_{e e^*} x_{e^* e}$ in `FreeProjectionSemigroup S`
representing an idempotent $e \in E(S)$. -/
def pgFactor (e : IdempotentPoset S) : FreeProjectionSemigroup S :=
  pgOf ⟨e.val * star e.val, RegularStarSemigroup.mul_star_self_mem_projections e.val⟩ *
    pgOf ⟨star e.val * e.val, RegularStarSemigroup.star_mul_self_mem_projections e.val⟩

lemma pgFactor_def (e : IdempotentPoset S) :
    pgFactor e =
      pgOf ⟨e.val * star e.val, RegularStarSemigroup.mul_star_self_mem_projections e.val⟩ *
        pgOf ⟨star e.val * e.val, RegularStarSemigroup.star_mul_self_mem_projections e.val⟩ := rfl

lemma pgFactor_isIdempotentElem (e : IdempotentPoset S) : IsIdempotentElem (pgFactor e) :=
  pgOf_mul_isIdempotentElem _ _

@[simp, grind =] theorem pgProjHom_pgFactor (e : IdempotentPoset S) :
    pgProjHom (pgFactor e) = e.val := by
  rw [pgFactor_def, map_mul, pgProjHom_pgOf, pgProjHom_pgOf]
  exact RegularStarSemigroup.mul_star_mul_star_mul_of_isIdempotentElem e.isIdempotent

@[simp] theorem pgFactor_of_mem_projections (p : RegularStarSemigroup.projections S) :
    pgFactor ⟨p.1, p.2.1⟩ = pgOf p := by
  have h1 : (⟨p.1 * star p.1, RegularStarSemigroup.mul_star_self_mem_projections p.1⟩ :
      RegularStarSemigroup.projections S) = p := Subtype.ext (by dsimp only; rw [p.2.2, p.2.1])
  have h2 : (⟨star p.1 * p.1, RegularStarSemigroup.star_mul_self_mem_projections p.1⟩ :
      RegularStarSemigroup.projections S) = p := Subtype.ext (by dsimp only; rw [p.2.2, p.2.1])
  rw [pgFactor_def, h1, h2, (pgOf_isIdempotentElem p).eq]

private lemma pgFactor_star (e : IdempotentPoset S) (he : IsIdempotentElem (star e.val)) :
    star (pgFactor e) = pgFactor ⟨star e.val, he⟩ := by
  simp only [pgFactor_def, star_mul, star_pgOf, star_star]

private lemma pgFactor_mul_of_biorderL {e f : IdempotentPoset S} (h : BiorderL e f) :
    pgFactor e * pgFactor f = pgFactor e := by
  let q₁ : RegularStarSemigroup.projections S :=
    ⟨_, RegularStarSemigroup.star_mul_self_mem_projections e.val⟩
  let p₂ : RegularStarSemigroup.projections S :=
    ⟨_, RegularStarSemigroup.mul_star_self_mem_projections f.val⟩
  let q₂ : RegularStarSemigroup.projections S :=
    ⟨_, RegularStarSemigroup.star_mul_self_mem_projections f.val⟩
  have hqf : q₁.1 * f.val = q₁.1 := by
    change star e.val * e.val * f.val = star e.val * e.val; rw [mul_assoc, h.mul_eq_left]
  have hfq : star f.val * q₁.1 = q₁.1 := by
    simpa only [star_mul, q₁.2.2, star_star] using congrArg star hqf
  have hq₂q₁_val : q₂.1 * q₁.1 = q₁.1 := by
    change star f.val * f.val * q₁.1 = q₁.1
    calc star f.val * f.val * q₁.1 = star f.val * f.val * (star f.val * q₁.1) := by rw [hfq]
      _ = (star f.val * f.val * star f.val) * q₁.1 := by simp only [mul_assoc]
      _ = q₁.1 := by rw [RegularStarSemigroup.star_mul_self_mul_star, hfq]
  have hq₂q₁ : pgOf q₂ * pgOf q₁ = pgOf q₁ :=
    eq_of_isIdempotentElem_of_pgProjHom_eq (pgOf_mul_isIdempotentElem q₂ q₁)
      (pgOf_isIdempotentElem q₁) (by rw [map_mul, pgProjHom_pgOf, pgProjHom_pgOf, hq₂q₁_val])
  have hconj : RegularStarSemigroup.projConj q₁ p₂ = q₁ := by
    apply Subtype.val_injective; rw [RegularStarSemigroup.coe_projConj]
    change q₁.1 * (f.val * star f.val) * q₁.1 = q₁.1
    rw [← mul_assoc q₁.1 f.val, hqf, mul_assoc, hfq, q₁.2.1]
  have h_mid_idem : IsIdempotentElem (pgOf q₁ * pgFactor f) := by
    change (pgOf q₁ * (pgOf p₂ * pgOf q₂)) * (pgOf q₁ * (pgOf p₂ * pgOf q₂)) =
      pgOf q₁ * (pgOf p₂ * pgOf q₂)
    calc (pgOf q₁ * (pgOf p₂ * pgOf q₂)) * (pgOf q₁ * (pgOf p₂ * pgOf q₂)) =
          pgOf q₁ * pgOf p₂ * (pgOf q₂ * pgOf q₁) * pgOf p₂ * pgOf q₂ := by simp only [mul_assoc]
      _ = (pgOf q₁ * pgOf p₂ * pgOf q₁) * pgOf p₂ * pgOf q₂ := by rw [hq₂q₁]
      _ = pgOf q₁ * (pgOf p₂ * pgOf q₂) := by
        rw [pgOf_mul_pgOf_mul_pgOf, hconj]; simp only [mul_assoc]
  have h_mid : pgOf q₁ * pgFactor f = pgOf q₁ :=
    eq_of_isIdempotentElem_of_pgProjHom_eq h_mid_idem (pgOf_isIdempotentElem q₁)
      (by rw [map_mul, pgProjHom_pgOf, pgProjHom_pgFactor, hqf])
  rw [pgFactor_def e, mul_assoc, h_mid]

private lemma pgFactor_mul_of_biorderR {e f : IdempotentPoset S} (h : BiorderR e f) :
    pgFactor f * pgFactor e = pgFactor e := by
  have he : IsIdempotentElem (star e.val) := by
    change star e.val * star e.val = star e.val; rw [← star_mul, e.isIdempotent.eq]
  have hf : IsIdempotentElem (star f.val) := by
    change star f.val * star f.val = star f.val; rw [← star_mul, f.isIdempotent.eq]
  have hL : BiorderL (⟨star e.val, he⟩ : IdempotentPoset S) ⟨star f.val, hf⟩ :=
    biorderL_iff.mpr ((congrArg star h.mul_eq_right.symm).trans (star_mul f.val e.val))
  have hstep := congrArg star (pgFactor_mul_of_biorderL hL)
  rw [star_mul, ← pgFactor_star e he, ← pgFactor_star f hf, star_star, star_star] at hstep
  exact hstep

/-- Basic-pair relation preservation in `FreeProjectionSemigroup S` via `pgFactor`. -/
theorem pgFactor_mul_of_isBasicPair {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    pgFactor e * pgFactor f = pgFactor ⟨e.val * f.val, h.isIdempotentElem_mul⟩ := by
  have hidem : IsIdempotentElem (pgFactor e * pgFactor f) := by
    rcases h with hL | hR | hL | hR
    · rw [pgFactor_mul_of_biorderL hL]; exact pgFactor_isIdempotentElem e
    · change (pgFactor e * pgFactor f) * (pgFactor e * pgFactor f) = pgFactor e * pgFactor f
      rw [mul_assoc (pgFactor e), ← mul_assoc (pgFactor f), pgFactor_mul_of_biorderR hR,
        ← mul_assoc, (pgFactor_isIdempotentElem e).eq]
    · change (pgFactor e * pgFactor f) * (pgFactor e * pgFactor f) = pgFactor e * pgFactor f
      rw [mul_assoc (pgFactor e), ← mul_assoc (pgFactor f), pgFactor_mul_of_biorderL hL,
        (pgFactor_isIdempotentElem f).eq]
    · rw [pgFactor_mul_of_biorderR hR]; exact pgFactor_isIdempotentElem f
  exact eq_of_isIdempotentElem_of_pgProjHom_eq hidem (pgFactor_isIdempotentElem _)
    (by rw [map_mul, pgProjHom_pgFactor, pgProjHom_pgFactor, pgProjHom_pgFactor])

/-- Explicit semigroup isomorphism `FreeProjectionSemigroup S ≃* FreeProjectionFromIG S`. -/
def freeProjectionSemigroupMulEquivFromIG :
    FreeProjectionSemigroup S ≃* FreeProjectionFromIG S :=
  let hig {a b : IdempotentPoset S} (h : IsBasicPair a b) :
      pgFromIGOf a * pgFromIGOf b = pgFromIGOf ⟨a.val * b.val, h.isIdempotentElem_mul⟩ :=
    PresentedSemigroup.mk_eq_mk_of_mem
      (mem_pgFromIGRels_iff.mpr (Or.inl (mem_idempotentGenRels_iff.mpr ⟨a, b, h, rfl, rfl⟩)))
  let hmul (p q : RegularStarSemigroup.projections S) :
      pgFromIGOf ⟨p.1, p.2.1⟩ * pgFromIGOf ⟨q.1, q.2.1⟩ = pgFromIGOf ⟨p.1 * q.1,
        RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩ :=
    PresentedSemigroup.mk_eq_mk_of_mem (mem_pgFromIGRels_iff.mpr (Or.inr ⟨p, q, rfl, rfl⟩))
  let fwd : FreeProjectionSemigroup S →ₙ* FreeProjectionFromIG S :=
    pgLift (fun p ↦ pgFromIGOf ⟨p.1, p.2.1⟩)
      (fun p ↦ (hmul p p).trans (congrArg pgFromIGOf (IdempotentPoset.ext p.2.1)))
      (fun p q ↦ by
        rw [hmul p q]
        exact (hig (IsBasicPair.refl _)).trans (congrArg pgFromIGOf (IdempotentPoset.ext
          (RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2).eq)))
      (fun p q ↦ by
        let epq : IdempotentPoset S :=
          ⟨p.1 * q.1, RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩
        have hR : BiorderR epq ⟨p.1, p.2.1⟩ := by
          rw [biorderR_iff]; change p.1 * q.1 = p.1 * (p.1 * q.1); rw [← mul_assoc, p.2.1]
        rw [hmul p q]; exact hig hR.isBasicPair)
  let bwd : FreeProjectionFromIG S →ₙ* FreeProjectionSemigroup S :=
    PresentedSemigroup.lift pgFactor fun _ _ huv ↦ by
      rcases mem_pgFromIGRels_iff.mp huv with huv_ig | ⟨p, q, rfl, rfl⟩
      · obtain ⟨e, f, h, rfl, rfl⟩ := mem_idempotentGenRels_iff.mp huv_ig
        simpa only [map_mul, FreeSemigroup.lift_of] using pgFactor_mul_of_isBasicPair h
      · simpa only [map_mul, FreeSemigroup.lift_of, pgFactor_of_mem_projections] using
          eq_of_isIdempotentElem_of_pgProjHom_eq (pgOf_mul_isIdempotentElem p q)
            (pgFactor_isIdempotentElem _)
            (by rw [map_mul, pgProjHom_pgOf, pgProjHom_pgOf, pgProjHom_pgFactor])
  MulHom.toMulEquiv fwd bwd
    (FreeProjectionSemigroup.ext fun p ↦ pgFactor_of_mem_projections p)
    (FreeProjectionFromIG.ext fun e ↦ by
      change fwd (pgFactor e) = pgFromIGOf e; rw [pgFactor_def, map_mul]
      exact (hmul _ _).trans (congrArg pgFromIGOf (IdempotentPoset.ext
        (RegularStarSemigroup.mul_star_mul_star_mul_of_isIdempotentElem e.isIdempotent))))

@[simp, grind =] theorem freeProjectionSemigroupMulEquivFromIG_pgOf
    (p : RegularStarSemigroup.projections S) :
    freeProjectionSemigroupMulEquivFromIG (pgOf p) = pgFromIGOf ⟨p.1, p.2.1⟩ := rfl

@[simp, grind =] theorem freeProjectionSemigroupMulEquivFromIG_symm_pgFromIGOf
    (e : IdempotentPoset S) :
    freeProjectionSemigroupMulEquivFromIG.symm (pgFromIGOf e) = pgFactor e := rfl

/-- `(PG5)`: the natural surmorphism
$\theta : \mathrm{IG}(E(S)) \to_{\mathrm{n}*} \mathrm{PG}(P(S))$ sending
$x_e \mapsto x_{e e^*} x_{e^* e}$. -/
def igToPGHom : FreeIdempotentSemigroup S →ₙ* FreeProjectionSemigroup S :=
  FreeIdempotentSemigroup.lift pgFactor fun _ _ h ↦ pgFactor_mul_of_isBasicPair h

@[simp, grind =] theorem igToPGHom_igOf (e : IdempotentPoset S) :
    igToPGHom (igOf e) = pgFactor e := rfl

@[simp] theorem pgProjHom_comp_igToPGHom : pgProjHom.comp (igToPGHom (S := S)) = igProjHom :=
  FreeIdempotentSemigroup.ext fun e ↦ pgProjHom_pgFactor e

@[simp, grind =] theorem pgProjHom_igToPGHom (a : FreeIdempotentSemigroup S) :
    pgProjHom (igToPGHom a) = igProjHom a :=
  DFunLike.congr_fun pgProjHom_comp_igToPGHom a

/-- `(PG5)`: `igToPGHom` is surjective. -/
theorem igToPGHom_surjective : Function.Surjective (igToPGHom (S := S)) := by
  intro y
  induction y using FreeProjectionSemigroup.inductionOn with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p =>
      exact ⟨igOf ⟨p.1, p.2.1⟩, by rw [pgMk_of, igToPGHom_igOf, pgFactor_of_mem_projections]⟩
    | ih2 p u _ ihu =>
      obtain ⟨au, hau⟩ := ihu
      exact ⟨igOf ⟨p.1, p.2.1⟩ * au, by
        rw [map_mul, igToPGHom_igOf, pgFactor_of_mem_projections, hau, map_mul, pgMk_of]⟩

/-- `(PG6)`: within $R_{x_{e_0}}$, `igToPGHom` preserves and reflects Green's
$\mathcal{L}$-relation. -/
theorem greenL_igToPGHom_iff_of_greenR {e₀ : IdempotentPoset S}
    {a b : FreeIdempotentSemigroup S} (ha : GreenR a (igOf e₀)) (hb : GreenR b (igOf e₀)) :
    GreenL (igToPGHom a) (igToPGHom b) ↔ GreenL a b := by
  rw [greenL_iff_pgProjHom, pgProjHom_igToPGHom, pgProjHom_igToPGHom,
    greenL_iff_igProjHom_of_greenR ha hb]

/-- Induced group homomorphism on maximal subgroups from `igToPGHom`. -/
def igToPGHomMaximalSubgroup (e : IdempotentPoset S) :
    IdempotentPoset.MaximalSubgroup ⟨igOf e, igOf_isIdempotentElem e⟩ →*
      IdempotentPoset.MaximalSubgroup ⟨igToPGHom (igOf e), pgFactor_isIdempotentElem e⟩ where
  toFun x := ⟨igToPGHom x.val, by simpa only [mem_greenHClass_iff] using x.mem.map igToPGHom⟩
  map_one' := IdempotentPoset.MaximalSubgroup.ext rfl
  map_mul' x y := IdempotentPoset.MaximalSubgroup.ext (map_mul igToPGHom x.val y.val)

@[grind =] theorem igToPGHomMaximalSubgroup_val (e : IdempotentPoset S)
    (x : IdempotentPoset.MaximalSubgroup ⟨igOf e, igOf_isIdempotentElem e⟩) :
    (igToPGHomMaximalSubgroup e x).val = igToPGHom x.val := rfl

/-- `(PG6)`: `igToPGHomMaximalSubgroup` is surjective onto the maximal subgroup of
$\mathrm{PG}(P(S))$ at `igToPGHom (igOf e)`. -/
theorem igToPGHomMaximalSubgroup_surjective (e : IdempotentPoset S) :
    Function.Surjective (igToPGHomMaximalSubgroup e) := by
  classical
  intro y
  have htop : Subsemigroup.closure
      {f : FreeProjectionSemigroup S | IsIdempotentElem f} = ⊤ := by
    rw [eq_top_iff]; intro z
    induction z using FreeProjectionSemigroup.inductionOn with
    | h w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 p => exact fun _ ↦ Subsemigroup.subset_closure (pgOf_isIdempotentElem p)
      | ih2 p u _ ihu =>
        intro _; rw [map_mul, pgMk_of]
        exact (Subsemigroup.closure _).mul_mem
          (Subsemigroup.subset_closure (pgOf_isIdempotentElem p)) (ihu trivial)
  obtain ⟨L, hL, _, hL_idem, hL_prod, hy_head, hAlt, hLast_y⟩ :=
    fitzGerald_hall_factorization (RegularStarSemigroup.isRegular _ y.val)
      (htop ▸ Subsemigroup.mem_top y.val)
  let liftIdem : FreeProjectionSemigroup S → IdempotentPoset S := fun f ↦
    if hf : IsIdempotentElem f then ⟨pgProjHom f, hf.map pgProjHom⟩ else e
  have h_lift_val : ∀ f, IsIdempotentElem f → (liftIdem f).val = pgProjHom f := fun f hf ↦ by
    simp only [liftIdem]; split_ifs; rfl
  have h_lift_eq : ∀ f ∈ L, igToPGHom (igOf (liftIdem f)) = f := fun f hf ↦ by
    rw [igToPGHom_igOf]
    exact eq_of_isIdempotentElem_of_pgProjHom_eq (pgFactor_isIdempotentElem _) (hL_idem f hf)
      (by rw [pgProjHom_pgFactor, h_lift_val f (hL_idem f hf)])
  let LIG : List (FreeIdempotentSemigroup S) := L.map fun f ↦ igOf (liftIdem f)
  have hLIG_ne : LIG ≠ [] := fun hm ↦ hL (List.map_eq_nil_iff.mp hm)
  have hLIG_idem : ∀ z ∈ LIG, IsIdempotentElem z := by
    rintro z hz; rcases List.mem_map.mp hz with ⟨f, _, rfl⟩; exact igOf_isIdempotentElem _
  have hLIG_chain : ∀ (i : ℕ) (hi : i + 1 < LIG.length),
      GreenL LIG[i] LIG[i + 1] ∨ GreenR LIG[i] LIG[i + 1] := by
    intro i hi; have hiL : i + 1 < L.length := List.length_map _ ▸ hi
    simp only [LIG, List.getElem_map, greenL_igOf_iff, greenR_igOf_iff]
    rw [h_lift_val _ (hL_idem _ (List.getElem_mem (Nat.lt_of_succ_lt hiL))),
      h_lift_val _ (hL_idem _ (List.getElem_mem hiL))]
    have hc := hAlt i hiL; split_ifs at hc
    · exact Or.inl (hc.map pgProjHom)
    · exact Or.inr (hc.map pgProjHom)
  obtain ⟨hR_prod, hL_prod_ig⟩ :=
    greenR_and_greenL_listProd_of_chain LIG hLIG_ne hLIG_idem hLIG_chain
  have hR_head : GreenR (LIG.head hLIG_ne) (igOf e) := by
    rw [List.head_map, greenR_igOf_iff, h_lift_val _ (hL_idem _ (List.head_mem hL))]
    simpa only [pgProjHom_igToPGHom, igProjHom_igOf] using
      (hy_head.symm.trans y.mem.greenR).map pgProjHom
  have hL_last : GreenL (LIG.getLast hLIG_ne) (igOf e) := by
    rw [List.getLast_map, greenL_igOf_iff, h_lift_val _ (hL_idem _ (List.getLast_mem hL))]
    simpa only [pgProjHom_igToPGHom, igProjHom_igOf] using
      (hLast_y.trans y.mem.greenL).map pgProjHom
  refine ⟨⟨listProd LIG hLIG_ne, ⟨hL_prod_ig.trans hL_last, hR_prod.trans hR_head⟩⟩,
    IdempotentPoset.MaximalSubgroup.ext ?_⟩
  change igToPGHom (listProd LIG hLIG_ne) = y.val
  have hmap_prod : ∀ (M : List (FreeProjectionSemigroup S)) (hM : M ≠ []),
      (∀ f ∈ M, igToPGHom (igOf (liftIdem f)) = f) →
        igToPGHom (listProd (M.map fun f ↦ igOf (liftIdem f))
          (fun hm ↦ hM (List.map_eq_nil_iff.mp hm))) = listProd M hM := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro hM; exact (hM rfl).elim
    | append_singleton M z ih =>
      intro _ hMz; cases M with
      | nil =>
        simp only [List.nil_append, List.map_cons, List.map_nil, listProd_singleton]
        exact hMz z List.mem_cons_self
      | cons a as =>
        have hM_ne : a :: as ≠ [] := List.cons_ne_nil a as
        simp only [List.map_append, List.map_singleton]
        rw [listProd_append_singleton _ (fun hm ↦ hM_ne (List.map_eq_nil_iff.mp hm)),
          listProd_append_singleton (a :: as) hM_ne z, map_mul,
          ih hM_ne fun f hf ↦ hMz f (List.mem_append_left [z] hf),
          hMz z (List.mem_append_right _ List.mem_cons_self)]
  exact (hmap_prod L hL h_lift_eq).trans hL_prod

end PresentationEquivalence

/-! ### 5. `[Nontrivial]` Non-Vacuity and Separation Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` non-vacuity and separation witnesses for $\mathrm{IG}(E)$ and
$\mathrm{PG}(P)$:
1. On `RectangularStarBand (Fin 2)`: distinct generators `igOf e00 ≠ igOf e11`, surjective
   `igToPGHom`, idempotent `pgOf p0 * pgOf p1` outside `Set.range pgOf`, and nontrivial
   `BiorderEquiv.toIGMulEquiv` action.
2. On `Matrix (Fin 2) (Fin 2) ℤ`: a non-regular element `igOf e * igOf f` in `IG(E)`. -/
theorem exists_nontrivial_freeIdempotent_and_freeProjection_witnesses :
    (∃ (p₀ p₁ : RegularStarSemigroup.projections (RectangularStarBand (Fin 2)))
        (φ : BiorderEquiv (IdempotentPoset (RectangularStarBand (Fin 2)))
          (IdempotentPoset (RectangularStarBand (Fin 2)))),
        Nontrivial (RectangularStarBand (Fin 2)) ∧
        igOf ⟨p₀.1, p₀.2.1⟩ ≠ igOf ⟨p₁.1, p₁.2.1⟩ ∧
        Function.Surjective (igToPGHom (S := RectangularStarBand (Fin 2))) ∧
        IsIdempotentElem (pgOf p₀ * pgOf p₁) ∧
        pgOf p₀ * pgOf p₁ ∉ Set.range (pgOf (S := RectangularStarBand (Fin 2))) ∧
        φ.toIGMulEquiv (igOf ⟨p₀.1, p₀.2.1⟩) = igOf ⟨p₁.1, p₁.2.1⟩) ∧
      (∃ (e f : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ)),
        Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
        ¬ IsVonNeumannRegularElem (igOf e * igOf f)) := by
  refine ⟨?_, ?_⟩
  · let p₀ : RegularStarSemigroup.projections (RectangularStarBand (Fin 2)) := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    let p₁ : RegularStarSemigroup.projections (RectangularStarBand (Fin 2)) := ⟨⟨1, 1⟩, ⟨rfl, rfl⟩⟩
    let φ : BiorderEquiv (IdempotentPoset (RectangularStarBand (Fin 2)))
        (IdempotentPoset (RectangularStarBand (Fin 2))) :=
      IdempotentPoset.mapBiorderEquiv
        { toFun := fun x ↦ ⟨1 - x.fst, 1 - x.snd⟩, invFun := fun x ↦ ⟨1 - x.fst, 1 - x.snd⟩
          left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
          right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
          map_mul' := fun _ _ ↦ rfl }
    refine ⟨p₀, p₁, φ, inferInstance,
      fun h ↦ absurd (congrArg (fun a ↦ (igProjHom a).fst) h) (by decide),
      igToPGHom_surjective, pgOf_mul_isIdempotentElem p₀ p₁, ?_, ?_⟩
    · rintro ⟨q, hq⟩
      have hval := congrArg pgProjHom hq
      rw [map_mul, pgProjHom_pgOf, pgProjHom_pgOf, pgProjHom_pgOf] at hval
      have hproj : q.1.snd = q.1.fst := congrArg RectangularStarBand.fst q.2.2
      rw [hval] at hproj; exact absurd hproj (by decide)
    · rw [BiorderEquiv.toIGMulEquiv_igOf]
      exact congrArg igOf (IdempotentPoset.ext (RectangularStarBand.ext rfl rfl))
  · let e : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) :=
      ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    let f : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) :=
      ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    refine ⟨e, f, inferInstance, fun ⟨x, hx⟩ ↦ ?_⟩
    have hreg := congrArg igProjHom hx.eq
    rw [map_mul, map_mul, map_mul, igProjHom_igOf, igProjHom_igOf] at hreg
    have h00 := congrArg (fun M ↦ M 0 0) hreg
    simp [Matrix.mul_apply, e, f] at h00; omega

end NontrivialWitnesses

end Semigroup
