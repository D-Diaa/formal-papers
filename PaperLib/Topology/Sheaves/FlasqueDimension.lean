module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.Topology.Sheaves.Godement
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic

import Mathlib.Algebra.Homology.Augment
import TauCeti.Algebra.Homology.Ext.AcyclicResolution
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Cohomology.Basic
import TauCeti.Topology.Sheaves.Cohomology.Restriction

/-!
# Flasque Dimension and Sheaf Cohomological Dimension

This module develops the homological dimension calculus for sheaves of abelian groups on a
topological space $X$, together with the global and local sheaf cohomological dimensions of $X$:
relative-cohomology characterization of zero and flasque sheaves, Galois connections in
`WithBot ℕ∞`, comparison with injective dimension, short-exact dimension shifting, the Godement
cosyzygy and bounded flasque resolution criteria, closed-embedding and open-subspace permanence,
the fundamental sandwich $\mathrm{cd}(X) \le \mathrm{lcd}(X) \le \sup_F \mathrm{fdim}(F) \le
\mathrm{lcd}(X) + 1$, top-degree restriction surjectivity, and discrete witnesses on
`TopCat.of Bool`.

## Main definitions

- `PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLT`,
  `PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLE`,
  `PaperLib.CategoryTheory.Sheaf.flasqueDim`
- `PaperLib.CategoryTheory.Sheaf.relativeFreeYonedaSheafBotIso`,
  `PaperLib.CategoryTheory.Sheaf.relativeH'BotAddEquiv`
- `PaperLib.TopCat.HasSheafCohomologicalDimLT`,
  `PaperLib.TopCat.HasSheafCohomologicalDimLE`,
  `PaperLib.TopCat.sheafCohomologicalDim`
- `PaperLib.TopCat.HasLocalSheafCohomologicalDimLT`,
  `PaperLib.TopCat.HasLocalSheafCohomologicalDimLE`,
  `PaperLib.TopCat.localSheafCohomologicalDim`

## Main results

- `PaperLib.CategoryTheory.Sheaf.isFlasque_iff_subsingleton_relativeH'_one`,
  `PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_zero_iff_isFlasque`
- `PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_iff_isFlasque_godement_cosyzygy`,
  `PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_iff_exists_flasque_resolution`
- `PaperLib.TopCat.sheafCohomologicalDim_le_of_isClosedEmbedding`,
  `PaperLib.TopCat.localSheafCohomologicalDim_le_of_isClosedEmbedding`,
  `PaperLib.TopCat.localSheafCohomologicalDim_open_le`,
  `PaperLib.TopCat.sheafCohomologicalDim_open_le_localSheafCohomologicalDim`
- `PaperLib.TopCat.sheafCohomologicalDim_le_localSheafCohomologicalDim`,
  `PaperLib.TopCat.localSheafCohomologicalDim_le_iSup_flasqueDim`,
  `PaperLib.TopCat.iSup_flasqueDim_le_localSheafCohomologicalDim_add_one`,
  `PaperLib.TopCat.HasLocalSheafCohomologicalDimLE.hasFlasqueDimLE_iff_surjective`,
  `PaperLib.TopCat.isFlasque_sheaf_bool_obj`

## References

- A. Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. (2) 9 (1957),
  119–221.
- G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics 170, Springer-Verlag,
  New York, 1997.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer-Verlag, Berlin, 2006.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian
open TauCeti.CategoryTheory (freeYonedaSheafFunctor freeYonedaSheafSectionsEquiv
  relativeFreeYonedaSheaf relativeFreeYonedaSequence_shortExact sheafH'_eq
  cohomologyPresheafFunctor_eq cohomologyPresheafObjIsoSheafCongr cohomologyZeroSectionsEquiv)

universe u

private lemma sInf_lt_natCast_iff_of_monotone {P : ℕ → Prop} (hP : Monotone P) (m : ℕ) :
    sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → P i} < (m : WithBot ℕ∞) ↔ P m := by
  refine ⟨fun h ↦ csInf_mem (s := {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → P i}) ⟨⊤, by simp⟩ m h,
    fun h ↦ sInf_lt_iff.2 ?_⟩
  rcases m with _ | m
  · exact ⟨⊥, fun i _ ↦ hP (Nat.zero_le i) h, by decide⟩
  · exact ⟨m, fun i hi ↦ hP (by simpa [ENat.WithBot.lt_add_one_iff] using hi) h,
      by simp [ENat.WithBot.lt_add_one_iff]⟩

private lemma withBotENat_le_iff {a b : WithBot ℕ∞} :
    a ≤ b ↔ (b = ⊥ → a = ⊥) ∧ ∀ n : ℕ, b ≤ n → a ≤ n := by
  refine ⟨fun h ↦ ⟨fun hb ↦ le_bot_iff.1 (hb ▸ h), fun _ hn ↦ h.trans hn⟩, fun ⟨hb, hn⟩ ↦ ?_⟩
  induction b with
  | bot => exact (hb rfl).le
  | coe b =>
    induction b with
    | top => exact le_top
    | coe n => exact hn n le_rfl

private lemma subsingleton_of_addCommGrpIso {A B : AddCommGrpCat.{u}} (e : A ≅ B)
    [Subsingleton B] : Subsingleton A :=
  e.addCommGroupIsoToAddEquiv.injective.subsingleton

namespace PaperLib.CategoryTheory.Sheaf

variable {X : TopCat.{u}}

/-- A sheaf of abelian groups $F$ on $X$ has flasque dimension strictly less than $m$ if
$H^k(V, U; F) = 0$ for all $k \ge m$ and all open inclusions $i : U \longrightarrow V$. -/
@[expose] def HasFlasqueDimLT (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (m : ℕ) : Prop :=
  ∀ (k : ℕ), m ≤ k → ∀ ⦃U V : Opens X⦄ (i : U ⟶ V), Subsingleton (F.relativeH' i k)

theorem hasFlasqueDimLT_def (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (m : ℕ) :
    HasFlasqueDimLT F m =
      (∀ (k : ℕ), m ≤ k → ∀ ⦃U V : Opens X⦄ (i : U ⟶ V), Subsingleton (F.relativeH' i k)) := rfl

@[grind =]
theorem hasFlasqueDimLT_iff {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {m : ℕ} :
    HasFlasqueDimLT F m ↔
      ∀ (k : ℕ), m ≤ k → ∀ ⦃U V : Opens X⦄ (i : U ⟶ V), Subsingleton (F.relativeH' i k) :=
  Iff.rfl

/-- A sheaf of abelian groups $F$ on $X$ has flasque dimension at most $n$ if its relative sheaf
cohomology vanishes in all degrees $k \ge n + 1$. -/
abbrev HasFlasqueDimLE (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n : ℕ) : Prop := HasFlasqueDimLT F (n + 1)

/-- The flasque dimension of $F$ in `WithBot ℕ∞` ($\bot$ iff $F$ is a zero sheaf). -/
@[expose] noncomputable def flasqueDim
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasFlasqueDimLT F i}

theorem flasqueDim_def (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    flasqueDim F = sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasFlasqueDimLT F i} := rfl

end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.TopCat

/-- A topological space $X$ has global sheaf cohomological dimension strictly less than $m$ if
$H^k(X, F) = 0$ for every degree $k \ge m$ and every abelian sheaf $F$ on $X$. -/
@[expose] def HasSheafCohomologicalDimLT (X : TopCat.{u}) (m : ℕ) : Prop :=
  ∀ (k : ℕ), m ≤ k → ∀ (F : X.Sheaf AddCommGrpCat.{u}),
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k)

theorem hasSheafCohomologicalDimLT_def (X : TopCat.{u}) (m : ℕ) :
    HasSheafCohomologicalDimLT X m = ∀ (k : ℕ), m ≤ k →
      ∀ (F : X.Sheaf AddCommGrpCat.{u}), Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k) := rfl

@[grind =]
theorem hasSheafCohomologicalDimLT_iff {X : TopCat.{u}} {m : ℕ} :
    HasSheafCohomologicalDimLT X m ↔ ∀ (k : ℕ), m ≤ k →
      ∀ (F : X.Sheaf AddCommGrpCat.{u}), Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k) :=
  Iff.rfl

/-- Global sheaf cohomological dimension at most $n$: $H^k(X, F) = 0$ for all $k \ge n + 1$. -/
abbrev HasSheafCohomologicalDimLE (X : TopCat.{u}) (n : ℕ) : Prop :=
  HasSheafCohomologicalDimLT X (n + 1)

/-- The global sheaf cohomological dimension of $X$, valued in `WithBot ℕ∞`. -/
@[expose] noncomputable def sheafCohomologicalDim (X : TopCat.{u}) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasSheafCohomologicalDimLT X i}

theorem sheafCohomologicalDim_def (X : TopCat.{u}) :
    sheafCohomologicalDim X =
      sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasSheafCohomologicalDimLT X i} := rfl

/-- A topological space $X$ has local sheaf cohomological dimension strictly less than $m$ if
$H^k(U, F) = 0$ for all $k \ge m$, all open $U \subseteq X$, and all abelian sheaves $F$. -/
@[expose] def HasLocalSheafCohomologicalDimLT (X : TopCat.{u}) (m : ℕ) : Prop :=
  ∀ (k : ℕ), m ≤ k → ∀ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}), Subsingleton (F.H' k U)

theorem hasLocalSheafCohomologicalDimLT_def (X : TopCat.{u}) (m : ℕ) :
    HasLocalSheafCohomologicalDimLT X m =
      ∀ (k : ℕ), m ≤ k → ∀ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}),
        Subsingleton (F.H' k U) := rfl

@[grind =]
theorem hasLocalSheafCohomologicalDimLT_iff {X : TopCat.{u}} {m : ℕ} :
    HasLocalSheafCohomologicalDimLT X m ↔
      ∀ (k : ℕ), m ≤ k → ∀ (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}),
        Subsingleton (F.H' k U) := Iff.rfl

/-- Local sheaf cohomological dimension at most $n$: $H^k(U, F) = 0$ for all $k \ge n + 1$. -/
abbrev HasLocalSheafCohomologicalDimLE (X : TopCat.{u}) (n : ℕ) : Prop :=
  HasLocalSheafCohomologicalDimLT X (n + 1)

/-- The local sheaf cohomological dimension of $X$, valued in `WithBot ℕ∞`. -/
@[expose] noncomputable def localSheafCohomologicalDim (X : TopCat.{u}) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasLocalSheafCohomologicalDimLT X i}

theorem localSheafCohomologicalDim_def (X : TopCat.{u}) :
    localSheafCohomologicalDim X =
      sInf {d : WithBot ℕ∞ | ∀ i : ℕ, d < i → HasLocalSheafCohomologicalDimLT X i} := rfl

end PaperLib.TopCat

namespace PaperLib.CategoryTheory.Sheaf

variable {X : TopCat.{u}}

/-- The free abelian sheaf generated by the empty open subset $\bot \subseteq X$ is zero. -/
theorem isZero_freeYonedaSheaf_bot :
    IsZero ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj (⊥ : Opens X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) (⊥ : Opens X) _).injective
  have hz := (TopCat.Sheaf.isTerminalOfEqEmpty
    ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj (⊥ : Opens X)) rfl).isZero
  exact (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _

/-- Because the free abelian sheaf on $\bot$ vanishes, the relative free sheaf of $\bot \subseteq V$
is canonically isomorphic to the free abelian sheaf on $V$. -/
@[expose] noncomputable def relativeFreeYonedaSheafBotIso (V : Opens X) :
    relativeFreeYonedaSheaf (Opens.grothendieckTopology X)
        (homOfLE (bot_le : (⊥ : Opens X) ≤ V)) ≅
      (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj V :=
  cokernelIsoOfEq ((isZero_freeYonedaSheaf_bot (X := X)).eq_of_src
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
        (homOfLE (bot_le : (⊥ : Opens X) ≤ V))) 0) ≪≫ cokernelZeroIsoTarget

theorem relativeFreeYonedaSheafBotIso_def (V : Opens X) :
    relativeFreeYonedaSheafBotIso V =
      (cokernelIsoOfEq ((isZero_freeYonedaSheaf_bot (X := X)).eq_of_src
          ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
            (homOfLE (bot_le : (⊥ : Opens X) ≤ V))) 0) ≪≫ cokernelZeroIsoTarget) := rfl

@[reassoc (attr := simp)]
theorem cokernel_π_relativeFreeYonedaSheafBotIso_hom (V : Opens X) :
    cokernel.π ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
        (homOfLE (bot_le : (⊥ : Opens X) ≤ V))) ≫
      (relativeFreeYonedaSheafBotIso V).hom = 𝟙 _ := by
  simp [relativeFreeYonedaSheafBotIso_def]

/-- Relative sheaf cohomology of $\bot \subseteq V$ agrees with absolute sheaf cohomology over
$V$ in every degree. -/
@[expose] noncomputable def relativeH'BotAddEquiv (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens X)
    (k : ℕ) : F.relativeH' (homOfLE (bot_le : (⊥ : Opens X) ≤ V)) k ≃+ F.H' k V :=
  (TauCeti.extAddEquivOfIso (relativeFreeYonedaSheafBotIso (X := X) V) (Iso.refl F) k).trans
    (F.H'AddEquivExt k V).symm

theorem relativeH'BotAddEquiv_def (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens X) (k : ℕ) :
    relativeH'BotAddEquiv F V k =
      (TauCeti.extAddEquivOfIso (relativeFreeYonedaSheafBotIso (X := X) V) (Iso.refl F) k).trans
        (F.H'AddEquivExt k V).symm := rfl

/-- If $F$ has flasque dimension $< m$, then $H^k(V, F) = 0$ for all $k \ge m$ and open $V$. -/
theorem HasFlasqueDimLT.subsingleton_H' {F : X.Sheaf AddCommGrpCat.{u}} {m : ℕ}
    (hF : HasFlasqueDimLT F m) {k : ℕ} (hk : m ≤ k) (V : Opens X) : Subsingleton (F.H' k V) :=
  have := hF k hk (homOfLE (bot_le : (⊥ : Opens X) ≤ V))
  (relativeH'BotAddEquiv F V k).symm.injective.subsingleton

/-- If $F$ has flasque dimension $< m$, then $H^k(X, F) = 0$ for every $k \ge m$. -/
theorem HasFlasqueDimLT.subsingleton_H {F : X.Sheaf AddCommGrpCat.{u}} {m : ℕ}
    (hF : HasFlasqueDimLT F m) {k : ℕ} (hk : m ≤ k) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k) :=
  have := hF.subsingleton_H' hk (⊤ : Opens X)
  subsingleton_of_addCommGrpIso (F.cohomologyPresheafObjIsoH k isTerminalTop).symm

/-- A sheaf of abelian groups has flasque dimension $< 0$ if and only if it is a zero sheaf. -/
theorem hasFlasqueDimLT_zero_iff_isZero (F : X.Sheaf AddCommGrpCat.{u}) :
    HasFlasqueDimLT F 0 ↔ IsZero F := by
  refine ⟨fun hF ↦ ?_, fun hF k _ _ _ i ↦
    TauCeti.subsingleton_ext_of_isZero_right (relativeFreeYonedaSheaf _ i) hF k⟩
  have hsec (V : Opens X) : IsZero (F.obj.obj (op V)) := by
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    have := hF.subsingleton_H' (Nat.zero_le 0) V
    exact (cohomologyZeroSectionsEquiv F V).symm.injective.subsingleton
  have hpre : IsZero F.obj := (Functor.isZero_iff _).2 fun V ↦ hsec V.unop
  exact (IsZero.iff_id_eq_zero F).2
    ((fullyFaithfulSheafToPresheaf _ _).map_injective (hpre.eq_of_src _ _))

/-- An abelian sheaf on $X$ is flasque iff $H^1(V, U; F) = 0$ for all open inclusions $U \le V$. -/
theorem isFlasque_iff_subsingleton_relativeH'_one (F : X.Sheaf AddCommGrpCat.{u}) :
    TopCat.Presheaf.IsFlasque F.obj ↔
      ∀ ⦃U V : Opens X⦄ (i : U ⟶ V), Subsingleton (F.relativeH' i 1) := by
  refine ⟨fun _ _ _ i ↦
      _root_.CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque F i 0,
    fun h ↦ ⟨fun {V U} i ↦ ?_⟩⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  obtain ⟨t₀, ht₀⟩ :=
    (_root_.CategoryTheory.Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i.unop (add_zero 1)
      ((cohomologyZeroSectionsEquiv F U.unop).symm s)).1 ((h i.unop).elim _ _)
  refine ⟨cohomologyZeroSectionsEquiv F V.unop t₀, ?_⟩
  have hnat := TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_left F i.unop t₀
  simp only [Quiver.Hom.op_unop] at hnat ht₀
  rw [← hnat, ht₀, AddEquiv.apply_symm_apply]

/-- An abelian sheaf on $X$ has flasque dimension at most $0$ if and only if it is flasque. -/
theorem hasFlasqueDimLE_zero_iff_isFlasque (F : X.Sheaf AddCommGrpCat.{u}) :
    HasFlasqueDimLE F 0 ↔ TopCat.Presheaf.IsFlasque F.obj := by
  rw [isFlasque_iff_subsingleton_relativeH'_one]
  refine ⟨fun h _ _ i ↦ h 1 le_rfl i, fun h ↦ ?_⟩
  have := (isFlasque_iff_subsingleton_relativeH'_one F).2 h
  intro k hk _ _ i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 n]
  exact _root_.CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque F i n

/-- Monotonicity of `PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLT` in the degree bound. -/
theorem HasFlasqueDimLT.mono {F : X.Sheaf AddCommGrpCat.{u}} {m m' : ℕ}
    (hF : HasFlasqueDimLT F m) (hmm' : m ≤ m') : HasFlasqueDimLT F m' :=
  fun k hk _ _ i ↦ hF k (hmm'.trans hk) i

/-- Monotonicity of `PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLE` in the degree bound. -/
theorem HasFlasqueDimLE.mono {F : X.Sheaf AddCommGrpCat.{u}} {n n' : ℕ}
    (hF : HasFlasqueDimLE F n) (hnn' : n ≤ n') : HasFlasqueDimLE F n' :=
  HasFlasqueDimLT.mono hF (Nat.add_le_add_right hnn' 1)

/-- Galois characterization of `flasqueDim F < m` for $m \in \mathbb{N}$. -/
theorem flasqueDim_lt_natCast_iff (F : X.Sheaf AddCommGrpCat.{u}) (m : ℕ) :
    flasqueDim F < (m : WithBot ℕ∞) ↔ HasFlasqueDimLT F m :=
  sInf_lt_natCast_iff_of_monotone (fun _ _ h hF ↦ hF.mono h) m

/-- Galois characterization of `flasqueDim F ≤ n` for $n \in \mathbb{N}$. -/
theorem flasqueDim_le_natCast_iff (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    flasqueDim F ≤ (n : WithBot ℕ∞) ↔ HasFlasqueDimLE F n := by
  rw [← ENat.WithBot.lt_add_one_iff, ← Nat.cast_add_one, flasqueDim_lt_natCast_iff]

/-- The flasque dimension of $F$ equals $\bot$ if and only if $F$ is a zero sheaf. -/
theorem flasqueDim_eq_bot_iff (F : X.Sheaf AddCommGrpCat.{u}) : flasqueDim F = ⊥ ↔ IsZero F := by
  rw [← hasFlasqueDimLT_zero_iff_isZero, ← flasqueDim_lt_natCast_iff,
    Nat.cast_zero, WithBot.lt_zero_iff_eq_bot]

/-- The flasque dimension of $F$ equals $0$ if and only if $F$ is flasque and nonzero. -/
theorem flasqueDim_eq_zero_iff (F : X.Sheaf AddCommGrpCat.{u}) :
    flasqueDim F = 0 ↔ TopCat.Presheaf.IsFlasque F.obj ∧ ¬ IsZero F := by
  rw [← flasqueDim_eq_bot_iff, ← hasFlasqueDimLE_zero_iff_isFlasque, ← flasqueDim_le_natCast_iff,
    ← WithBot.lt_zero_iff_eq_bot, not_lt, Nat.cast_zero, le_antisymm_iff]

/-- Every bound `HasInjectiveDimensionLT F m` implies `HasFlasqueDimLT F m`. -/
theorem HasFlasqueDimLT.of_hasInjectiveDimensionLT (F : X.Sheaf AddCommGrpCat.{u}) (m : ℕ)
    [HasInjectiveDimensionLT F m] : HasFlasqueDimLT F m :=
  fun k hk _ _ i ↦ HasInjectiveDimensionLT.subsingleton F m k hk (relativeFreeYonedaSheaf _ i)

/-- The flasque dimension of an abelian sheaf is bounded above by its injective dimension. -/
theorem flasqueDim_le_injectiveDimension (F : X.Sheaf AddCommGrpCat.{u}) :
    flasqueDim F ≤ injectiveDimension F :=
  sInf_le_sInf fun _ hd i hi ↦ have := hd i hi; HasFlasqueDimLT.of_hasInjectiveDimensionLT F i

/-- Invariance of `PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLT` along isomorphisms of sheaves. -/
theorem HasFlasqueDimLT.of_iso {F G : X.Sheaf AddCommGrpCat.{u}} (e : F ≅ G) {m : ℕ}
    (hF : HasFlasqueDimLT F m) : HasFlasqueDimLT G m :=
  fun k hk _ _ i ↦
    have := hF k hk i
    (TauCeti.extAddEquivOfIso (Iso.refl _) e k).symm.injective.subsingleton

/-- Isomorphic sheaves of abelian groups have equal flasque dimension. -/
theorem flasqueDim_eq_of_iso {F G : X.Sheaf AddCommGrpCat.{u}} (e : F ≅ G) :
    flasqueDim F = flasqueDim G := by
  simp only [flasqueDim]; congr! 5 with d i; exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.CategoryTheory

/-- A retract of a sheaf of flasque dimension $< m$ also has flasque dimension $< m$. -/
theorem Retract.hasFlasqueDimLT {X : TopCat.{u}} {F G : X.Sheaf AddCommGrpCat.{u}}
    (h : Retract F G) {m : ℕ} (hG : Sheaf.HasFlasqueDimLT G m) : Sheaf.HasFlasqueDimLT F m := by
  intro k hk _ _ i
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hz : x.comp (Ext.mk₀ h.i) (add_zero k) = 0 := (hG k hk i).elim _ _
  rw [← x.comp_mk₀_id, ← h.retract, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    hz, Ext.zero_comp]

/-- Flasque dimension is monotone under retracts of sheaves. -/
theorem Retract.flasqueDim_le {X : TopCat.{u}} {F G : X.Sheaf AddCommGrpCat.{u}}
    (h : Retract F G) : Sheaf.flasqueDim F ≤ Sheaf.flasqueDim G :=
  sInf_le_sInf fun _ hd i hi ↦ Retract.hasFlasqueDimLT h (hd i hi)

namespace ShortComplex.ShortExact

variable {X : TopCat.{u}} {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)

include hS

/-- In $0 \to F_1 \to F_2 \to F_3 \to 0$, flasque dimension $< m$ on $F_1, F_3$ passes to $F_2$. -/
theorem hasFlasqueDimLT_X₂ {m : ℕ} (h₁ : Sheaf.HasFlasqueDimLT S.X₁ m)
    (h₃ : Sheaf.HasFlasqueDimLT S.X₃ m) : Sheaf.HasFlasqueDimLT S.X₂ m := by
  intro k hk _ _ i
  refine subsingleton_of_forall_eq 0 fun x₂ ↦ ?_
  obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS x₂ ((h₃ k hk i).elim _ _)
  rw [(h₁ k hk i).elim x₁ 0, Ext.zero_comp]

/-- In $0 \to F_1 \to F_2 \to F_3 \to 0$, `fdim F₃ < m` and `fdim F₂ < m + 1` give
`fdim F₁ < m + 1`. -/
theorem hasFlasqueDimLT_X₁ {m : ℕ} (h₃ : Sheaf.HasFlasqueDimLT S.X₃ m)
    (h₂ : Sheaf.HasFlasqueDimLT S.X₂ (m + 1)) : Sheaf.HasFlasqueDimLT S.X₁ (m + 1) := by
  rintro (_ | k) hk _ _ i
  · omega
  · refine subsingleton_of_forall_eq 0 fun x₁ ↦ ?_
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ ((h₂ (k + 1) hk i).elim _ _) rfl
    rw [(h₃ k (by omega) i).elim x₃ 0, Ext.zero_comp]

/-- In $0 \to F_1 \to F_2 \to F_3 \to 0$, `fdim F₂ < m` and `fdim F₁ < m + 1` give `fdim F₃ < m`. -/
theorem hasFlasqueDimLT_X₃ {m : ℕ} (h₂ : Sheaf.HasFlasqueDimLT S.X₂ m)
    (h₁ : Sheaf.HasFlasqueDimLT S.X₁ (m + 1)) : Sheaf.HasFlasqueDimLT S.X₃ m := by
  intro k hk _ _ i
  refine subsingleton_of_forall_eq 0 fun x₃ ↦ ?_
  have hx₃ : x₃.comp hS.extClass (Nat.add_comm k 1 ▸ rfl : k + 1 = k + 1) = 0 :=
    (h₁ (k + 1) (by omega) i).elim _ _
  obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x₃ rfl hx₃
  rw [(h₂ k hk i).elim x₂ 0, Ext.zero_comp]

/-- Dimension shifting along a flasque middle term $F_2$: $F_1$ has flasque dimension $\le n + 1$
if and only if $F_3$ has flasque dimension $\le n$. -/
theorem hasFlasqueDimLE_X₁_succ_iff_X₃ [TopCat.Presheaf.IsFlasque S.X₂.obj] (n : ℕ) :
    Sheaf.HasFlasqueDimLE S.X₁ (n + 1) ↔ Sheaf.HasFlasqueDimLE S.X₃ n := by
  have h₂ := (Sheaf.hasFlasqueDimLE_zero_iff_isFlasque S.X₂).2 inferInstance
  exact ⟨fun h₁ ↦ hasFlasqueDimLT_X₃ hS (h₂.mono (Nat.zero_le n)) h₁,
    fun h₃ ↦ hasFlasqueDimLT_X₁ hS h₃ (h₂.mono (Nat.zero_le (n + 1)))⟩

/-- Two-out-of-three bound `fdim F₂ ≤ max(fdim F₁, fdim F₃)` on a short exact sequence. -/
theorem flasqueDim_X₂_le_sup :
    Sheaf.flasqueDim S.X₂ ≤ Sheaf.flasqueDim S.X₁ ⊔ Sheaf.flasqueDim S.X₃ := by
  refine withBotENat_le_iff.2 ⟨?_, fun n hn ↦ ?_⟩
  · simpa [Sheaf.flasqueDim_eq_bot_iff] using fun h1 h3 ↦ hS.exact.isZero_of_both_isZero h1 h3
  · rw [sup_le_iff, Sheaf.flasqueDim_le_natCast_iff, Sheaf.flasqueDim_le_natCast_iff] at hn
    exact (Sheaf.flasqueDim_le_natCast_iff _ n).2 (hasFlasqueDimLT_X₂ hS hn.1 hn.2)

/-- Two-out-of-three bound `fdim F₁ ≤ max(fdim F₂, fdim F₃ + 1)` on a short exact sequence. -/
theorem flasqueDim_X₁_le_sup :
    Sheaf.flasqueDim S.X₁ ≤ Sheaf.flasqueDim S.X₂ ⊔ (Sheaf.flasqueDim S.X₃ + 1) := by
  refine withBotENat_le_iff.2 ⟨?_, fun n hn ↦ ?_⟩
  · have := hS.mono_f; simpa [Sheaf.flasqueDim_eq_bot_iff] using fun h _ ↦ h.of_mono S.f
  · rw [sup_le_iff, Sheaf.flasqueDim_le_natCast_iff, ENat.WithBot.add_one_le_natCast_iff,
      Sheaf.flasqueDim_lt_natCast_iff] at hn
    exact (Sheaf.flasqueDim_le_natCast_iff _ n).2 (hasFlasqueDimLT_X₁ hS hn.2 hn.1)

/-- Two-out-of-three bound `fdim F₃ + 1 ≤ max(fdim F₂ + 1, fdim F₁)` on a short exact sequence. -/
theorem flasqueDim_X₃_succ_le_sup :
    Sheaf.flasqueDim S.X₃ + 1 ≤ (Sheaf.flasqueDim S.X₂ + 1) ⊔ Sheaf.flasqueDim S.X₁ := by
  refine withBotENat_le_iff.2 ⟨?_, fun n hn ↦ ?_⟩
  · have := hS.epi_g; simpa [Sheaf.flasqueDim_eq_bot_iff] using fun h _ ↦ h.of_epi S.g
  · rw [sup_le_iff, ENat.WithBot.add_one_le_natCast_iff, Sheaf.flasqueDim_lt_natCast_iff,
      Sheaf.flasqueDim_le_natCast_iff] at hn
    exact ENat.WithBot.add_one_le_natCast_iff.2
      ((Sheaf.flasqueDim_lt_natCast_iff _ n).2 (hasFlasqueDimLT_X₃ hS hn.1 hn.2))

end ShortComplex.ShortExact

end PaperLib.CategoryTheory

namespace PaperLib.CategoryTheory.Sheaf

variable {X : TopCat.{u}}

private noncomputable def cosyzygyShiftIso {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasCokernels C] {G : C ⥤ C} (ι : 𝟭 C ⟶ G) :
    (n : ℕ) → ι.cosyzygyFunctor (n + 1) ≅ ι.cokernelFunctor ⋙ ι.cosyzygyFunctor n
  | 0 => Iso.refl _
  | n + 1 => Functor.isoWhiskerRight (cosyzygyShiftIso ι n) ι.cokernelFunctor

private lemma godementShortExact (F : X.Sheaf AddCommGrpCat.{u}) :
    (ShortComplex.mk ((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).app F)
      (cokernel.π ((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).app F))
      (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    mono_f := TauCeti.Topology.mono_toGodement_app AddCommGrpCat.{u} X F
    epi_g := inferInstance }

/-- A sheaf of abelian groups $F$ on $X$ has flasque dimension at most $n$ if and only if the
$n$-th Godement cosyzygy $Z^n(F)$ is flasque. -/
theorem hasFlasqueDimLE_iff_isFlasque_godement_cosyzygy (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    HasFlasqueDimLE F n ↔
      TopCat.Presheaf.IsFlasque
        (((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).cosyzygyFunctor n).obj F).obj := by
  induction n generalizing F with
  | zero => exact hasFlasqueDimLE_zero_iff_isFlasque F
  | succ m ih =>
    let ιG := TauCeti.Topology.toGodement AddCommGrpCat.{u} X
    have hS := godementShortExact F
    have : TopCat.Presheaf.IsFlasque
        (ShortComplex.mk (ιG.app F) (cokernel.π (ιG.app F)) (cokernel.condition _)).X₂.obj :=
      TauCeti.Topology.isFlasque_godement_obj AddCommGrpCat.{u} X F
    let e := (sheafToPresheaf _ _).mapIso ((cosyzygyShiftIso ιG m).app F)
    exact ((ShortComplex.ShortExact.hasFlasqueDimLE_X₁_succ_iff_X₃ hS m).trans
        (ih (cokernel (ιG.app F)))).trans
      ⟨fun h ↦ @TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ e.symm h,
        fun h ↦ @TopCat.Presheaf.IsFlasque.of_iso _ _ _ _ _ e h⟩

private lemma augment_quasiIso {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact)
    {L : CochainComplex C ℕ} (ιL : (CochainComplex.single₀ C).obj S.X₃ ⟶ L) [QuasiIso ιL] :
    ∃ (K : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj S.X₁ ⟶ K),
      QuasiIso ι ∧ K.X 0 = S.X₂ ∧ (∀ j, K.X (j + 1) = L.X j) := by
  let ι₀ : S.X₃ ⟶ L.X 0 := (CochainComplex.fromSingle₀Equiv L S.X₃ ιL).1
  have hι₀ : ι₀ ≫ L.d 0 1 = 0 := (CochainComplex.fromSingle₀Equiv L S.X₃ ιL).2
  have hex₀ := CochainComplex.exact_f_zero_of_quasiIsoAt ιL
  have : Mono ι₀ := inferInstanceAs (Mono (ιL.f 0))
  let K : CochainComplex C ℕ := L.augment (S.g ≫ ι₀) (by rw [Category.assoc, hι₀, comp_zero])
  let ι : (CochainComplex.single₀ C).obj S.X₁ ⟶ K :=
    (CochainComplex.fromSingle₀Equiv K S.X₁).symm ⟨S.f, (S.zero_assoc _).trans zero_comp⟩
  refine ⟨K, ι, ⟨fun n ↦ ?_⟩, rfl, fun _ ↦ rfl⟩
  rcases n with _ | _ | n
  · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
        ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono
          ({ τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := ι₀ } :
            S ⟶ ShortComplex.mk S.f (S.g ≫ ι₀) (by simp))).1 hS.exact, hS.mono_f⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          dsimp; simp only [Category.id_comp]
          exact ((Category.comp_id _).trans
            (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := K) S.f _)).symm)
        (by simp [K])
    all_goals rfl
  · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
    have : Epi S.g := hS.epi_g
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      ({ τ₁ := S.g, τ₂ := 𝟙 _, τ₃ := 𝟙 _ } :
        ShortComplex.mk (S.g ≫ ι₀) (L.d 0 1) (by simp [hι₀]) ⟶
          ShortComplex.mk ι₀ (L.d 0 1) hι₀)).2 hex₀
  · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
    exact (HomologicalComplex.exactAt_iff' L n (n + 1) (n + 2) (by simp) (by simp)).1
      (CochainComplex.exactAt_succ_of_quasiIsoAt ιL n)

private lemma hasFlasqueDimLE_cycles_of_flasque_resolution
    {K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ} (hExact : ∀ j, K.ExactAt (j + 1))
    (hFl : ∀ j, TopCat.Presheaf.IsFlasque (K.X j).obj) :
    ∀ (d m : ℕ), IsZero (K.cycles (m + 2 + d)) → HasFlasqueDimLE (K.cycles (m + 1)) d
  | 0, m, hz =>
    ShortComplex.ShortExact.hasFlasqueDimLT_X₁ (K.shortExact_resolution_succ hExact m)
      ((hasFlasqueDimLT_zero_iff_isZero _).2 hz)
      ((hasFlasqueDimLE_zero_iff_isFlasque _).2 (hFl (m + 1)))
  | d + 1, m, hz => by
    have hS := K.shortExact_resolution_succ hExact m
    have : TopCat.Presheaf.IsFlasque
        (ShortComplex.mk (K.iCycles (m + 1)) (K.toCycles (m + 1) (m + 2))
          (K.iCycles_toCycles _ _)).X₂.obj := hFl (m + 1)
    rw [ShortComplex.ShortExact.hasFlasqueDimLE_X₁_succ_iff_X₃ hS d]
    exact hasFlasqueDimLE_cycles_of_flasque_resolution hExact hFl d (m + 1)
      ((show (m + 1) + 2 + d = m + 2 + (d + 1) by omega) ▸ hz)

/-- A sheaf of abelian groups $F$ on $X$ has flasque dimension at most $n$ if and only if $F$
admits a quasi-isomorphism into a cochain complex of flasque sheaves vanishing above degree $n$. -/
theorem hasFlasqueDimLE_iff_exists_flasque_resolution (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ) :
    HasFlasqueDimLE F n ↔
      ∃ (K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ)
        (ι : (CochainComplex.single₀ _).obj F ⟶ K),
        QuasiIso ι ∧ (∀ j, TopCat.Presheaf.IsFlasque (K.X j).obj) ∧
          (∀ j, n < j → IsZero (K.X j)) := by
  constructor
  · intro hF
    induction n generalizing F with
    | zero =>
      refine ⟨(CochainComplex.single₀ _).obj F, 𝟙 _, inferInstance, ?_,
        fun j hj ↦ HomologicalComplex.isZero_single_obj_X _ 0 F j (by omega)⟩
      rintro (_ | j)
      · exact (hasFlasqueDimLE_zero_iff_isFlasque F).1 hF
      · exact TopCat.Presheaf.IsFlasque.of_isZero ((sheafToPresheaf _ _).map_isZero
          (HomologicalComplex.isZero_single_obj_X _ 0 F (j + 1) (by omega)))
    | succ m ih =>
      let ιG := TauCeti.Topology.toGodement AddCommGrpCat.{u} X
      have hS := godementShortExact F
      have hG0 : TopCat.Presheaf.IsFlasque
          (ShortComplex.mk (ιG.app F) (cokernel.π (ιG.app F)) (cokernel.condition _)).X₂.obj :=
        TauCeti.Topology.isFlasque_godement_obj AddCommGrpCat.{u} X F
      obtain ⟨L, ιL, _, hFlL, hZeroL⟩ :=
        ih (cokernel (ιG.app F))
          ((ShortComplex.ShortExact.hasFlasqueDimLE_X₁_succ_iff_X₃ hS m).1 hF)
      obtain ⟨K, ι, hqi, hK0, hKsucc⟩ := augment_quasiIso hS ιL
      refine ⟨K, ι, hqi, ?_, ?_⟩
      · rintro (_ | j) <;> [exact hK0 ▸ hG0; exact hKsucc j ▸ hFlL j]
      · rintro (_ | j) hj <;> [omega; exact hKsucc j ▸ hZeroL j (by omega)]
  · rintro ⟨K, ι, _, hFl, hZero⟩
    let ι₀ : F ⟶ K.X 0 := (CochainComplex.fromSingle₀Equiv K F ι).1
    have hι₀ : ι₀ ≫ K.d 0 1 = 0 := (CochainComplex.fromSingle₀Equiv K F ι).2
    have : Mono ι₀ := inferInstanceAs (Mono (ι.f 0))
    have hExact : ∀ j, K.ExactAt (j + 1) := fun j ↦ CochainComplex.exactAt_succ_of_quasiIsoAt ι j
    have hS₀ := K.shortExact_resolution_zero ι₀ hι₀
      (CochainComplex.exact_f_zero_of_quasiIsoAt ι) hExact
    have : TopCat.Presheaf.IsFlasque
        (ShortComplex.mk ι₀ (K.toCycles 0 1) (K.comp_toCycles_eq_zero 1 ι₀ hι₀)).X₂.obj := hFl 0
    have hzCycles : IsZero (K.cycles (n + 1)) :=
      (hZero (n + 1) (Nat.lt_succ_self n)).of_mono (K.iCycles (n + 1))
    rcases n with _ | m
    · exact ShortComplex.ShortExact.hasFlasqueDimLT_X₁ hS₀
        ((hasFlasqueDimLT_zero_iff_isZero _).2 hzCycles)
        ((hasFlasqueDimLE_zero_iff_isFlasque _).2 (hFl 0))
    · rw [ShortComplex.ShortExact.hasFlasqueDimLE_X₁_succ_iff_X₃ hS₀ m]
      exact hasFlasqueDimLE_cycles_of_flasque_resolution hExact hFl m 0
        ((show 0 + 2 + m = m + 1 + 1 by omega) ▸ hzCycles)

/-- If $F$ has flasque dimension $\le n$, then $H^k(V, F) = 0$ for all $k \ge n + 1$ and $V$. -/
theorem HasFlasqueDimLE.subsingleton_H' {F : X.Sheaf AddCommGrpCat.{u}} {n : ℕ}
    (hF : HasFlasqueDimLE F n) {k : ℕ} (hk : n + 1 ≤ k) (V : Opens X) : Subsingleton (F.H' k V) :=
  HasFlasqueDimLT.subsingleton_H' hF hk V

/-- If $F$ has flasque dimension $\le n$, then $H^k(X, F) = 0$ for every $k \ge n + 1$. -/
theorem HasFlasqueDimLE.subsingleton_H {F : X.Sheaf AddCommGrpCat.{u}} {n : ℕ}
    (hF : HasFlasqueDimLE F n) {k : ℕ} (hk : n + 1 ≤ k) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k) :=
  HasFlasqueDimLT.subsingleton_H hF hk

/-- If $F$ has flasque dimension $\le n$, then $H_S^k(W, F) = 0$ for all $k \ge n + 1$. -/
theorem HasFlasqueDimLE.subsingleton_supportedH {F : X.Sheaf AddCommGrpCat.{u}} {n : ℕ}
    (hF : HasFlasqueDimLE F n) (S : Closeds X) (W : Opens X) {k : ℕ} (hk : n + 1 ≤ k) :
    Subsingleton (F.supportedH S W k) :=
  hF k hk (S.complInclusion W)

/-- If $F$ has flasque dimension $\le n$, then $\mathcal{H}_S^k(F) = 0$ for all $k \ge n + 1$. -/
theorem HasFlasqueDimLE.isZero_supportedHSheaf {F : X.Sheaf AddCommGrpCat.{u}} {n : ℕ}
    (hF : HasFlasqueDimLE F n) (S : Closeds X) {k : ℕ} (hk : n + 1 ≤ k) :
    IsZero (F.supportedHSheaf S k) :=
  (TopCat.Presheaf.isZero_presheafToSheaf_obj_iff _).2 fun _ W _ hxW ↦
    have := hF.subsingleton_supportedH S W hk
    ⟨W, le_rfl, hxW, Subsingleton.elim (α := F.supportedH S W k) _ _⟩

end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.TopCat

section SpaceCohomologicalDimension

private lemma isZero_sheaf_of_isEmpty {X : TopCat.{u}} [IsEmpty X]
    (F : X.Sheaf AddCommGrpCat.{u}) : IsZero F := by
  have hpre : IsZero F.obj := (Functor.isZero_iff _).2 fun V ↦
    (TopCat.Sheaf.isTerminalOfEqEmpty F (by ext x; exact (IsEmpty.false x).elim)).isZero
  exact (IsZero.iff_id_eq_zero F).2
    ((fullyFaithfulSheafToPresheaf _ _).map_injective (hpre.eq_of_src _ _))

private lemma not_subsingleton_skyscraperSheaf_top {X : TopCat.{u}} (x : X)
    [(U : Opens X) → Decidable (x ∈ U)] :
    ¬ Subsingleton ((skyscraperSheaf (X := X) x (AddCommGrpCat.of (ULift.{u} ℤ))).obj.obj
      (op (⊤ : Opens X))) := by
  have : Nontrivial (AddCommGrpCat.of (ULift.{u} ℤ)) := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  have := (TauCeti.Topology.skyscraperSheafGlobalSectionsIso (X := X) x
    (AddCommGrpCat.of (ULift.{u} ℤ))).addCommGroupIsoToAddEquiv.symm.injective.nontrivial
  exact not_subsingleton _

/-- $X$ has global sheaf cohomological dimension $< 0$ if and only if $X$ is empty. -/
theorem hasSheafCohomologicalDimLT_zero_iff_isEmpty (X : TopCat.{u}) :
    HasSheafCohomologicalDimLT X 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ k _ F ↦
    TauCeti.subsingleton_ext_of_isZero_right _ (isZero_sheaf_of_isEmpty F) k⟩
  classical
  let F := skyscraperSheaf (X := X) x (AddCommGrpCat.of (ULift.{u} ℤ))
  have := h 0 le_rfl F
  have := subsingleton_of_addCommGrpIso (F.cohomologyPresheafObjIsoH 0 isTerminalTop)
  have := (cohomologyZeroSectionsEquiv F (⊤ : Opens X)).symm.injective.subsingleton
  exact not_subsingleton_skyscraperSheaf_top x this

/-- $X$ has local sheaf cohomological dimension $< 0$ if and only if $X$ is empty. -/
theorem hasLocalSheafCohomologicalDimLT_zero_iff_isEmpty (X : TopCat.{u}) :
    HasLocalSheafCohomologicalDimLT X 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ k _ _ F ↦ ?_⟩
  · classical
    let F := skyscraperSheaf (X := X) x (AddCommGrpCat.of (ULift.{u} ℤ))
    have := h 0 le_rfl ⊤ F
    have := (cohomologyZeroSectionsEquiv F (⊤ : Opens X)).symm.injective.subsingleton
    exact not_subsingleton_skyscraperSheaf_top x this
  · rw [sheafH'_eq]; exact TauCeti.subsingleton_ext_of_isZero_right _ (isZero_sheaf_of_isEmpty F) k

/-- Monotonicity of `PaperLib.TopCat.HasSheafCohomologicalDimLT` in the degree bound. -/
theorem HasSheafCohomologicalDimLT.mono {X : TopCat.{u}} {m m' : ℕ}
    (hX : HasSheafCohomologicalDimLT X m) (hmm' : m ≤ m') : HasSheafCohomologicalDimLT X m' :=
  fun k hk F ↦ hX k (hmm'.trans hk) F

/-- Monotonicity of `PaperLib.TopCat.HasSheafCohomologicalDimLE` in the degree bound. -/
theorem HasSheafCohomologicalDimLE.mono {X : TopCat.{u}} {n n' : ℕ}
    (hX : HasSheafCohomologicalDimLE X n) (hnn' : n ≤ n') : HasSheafCohomologicalDimLE X n' :=
  HasSheafCohomologicalDimLT.mono hX (Nat.add_le_add_right hnn' 1)

/-- Galois characterization of `sheafCohomologicalDim X < m` for $m \in \mathbb{N}$. -/
theorem sheafCohomologicalDim_lt_natCast_iff (X : TopCat.{u}) (m : ℕ) :
    sheafCohomologicalDim X < (m : WithBot ℕ∞) ↔ HasSheafCohomologicalDimLT X m :=
  sInf_lt_natCast_iff_of_monotone (fun _ _ h hX ↦ hX.mono h) m

/-- Galois characterization of `sheafCohomologicalDim X ≤ n` for $n \in \mathbb{N}$. -/
theorem sheafCohomologicalDim_le_natCast_iff (X : TopCat.{u}) (n : ℕ) :
    sheafCohomologicalDim X ≤ (n : WithBot ℕ∞) ↔ HasSheafCohomologicalDimLE X n := by
  rw [← ENat.WithBot.lt_add_one_iff, ← Nat.cast_add_one, sheafCohomologicalDim_lt_natCast_iff]

/-- The global sheaf cohomological dimension of $X$ equals $\bot$ if and only if $X$ is empty. -/
theorem sheafCohomologicalDim_eq_bot_iff_isEmpty (X : TopCat.{u}) :
    sheafCohomologicalDim X = ⊥ ↔ IsEmpty X := by
  rw [← hasSheafCohomologicalDimLT_zero_iff_isEmpty, ← sheafCohomologicalDim_lt_natCast_iff,
    Nat.cast_zero, WithBot.lt_zero_iff_eq_bot]

/-- Monotonicity of `PaperLib.TopCat.HasLocalSheafCohomologicalDimLT` in the degree bound. -/
theorem HasLocalSheafCohomologicalDimLT.mono {X : TopCat.{u}} {m m' : ℕ}
    (hX : HasLocalSheafCohomologicalDimLT X m) (hmm' : m ≤ m') :
    HasLocalSheafCohomologicalDimLT X m' := fun k hk U F ↦ hX k (hmm'.trans hk) U F

/-- Monotonicity of `PaperLib.TopCat.HasLocalSheafCohomologicalDimLE` in the degree bound. -/
theorem HasLocalSheafCohomologicalDimLE.mono {X : TopCat.{u}} {n n' : ℕ}
    (hX : HasLocalSheafCohomologicalDimLE X n) (hnn' : n ≤ n') :
    HasLocalSheafCohomologicalDimLE X n' :=
  HasLocalSheafCohomologicalDimLT.mono hX (Nat.add_le_add_right hnn' 1)

/-- Galois characterization of `localSheafCohomologicalDim X < m` for $m \in \mathbb{N}$. -/
theorem localSheafCohomologicalDim_lt_natCast_iff (X : TopCat.{u}) (m : ℕ) :
    localSheafCohomologicalDim X < (m : WithBot ℕ∞) ↔ HasLocalSheafCohomologicalDimLT X m :=
  sInf_lt_natCast_iff_of_monotone (fun _ _ h hX ↦ hX.mono h) m

/-- Galois characterization of `localSheafCohomologicalDim X ≤ n` for $n \in \mathbb{N}$. -/
theorem localSheafCohomologicalDim_le_natCast_iff (X : TopCat.{u}) (n : ℕ) :
    localSheafCohomologicalDim X ≤ (n : WithBot ℕ∞) ↔ HasLocalSheafCohomologicalDimLE X n := by
  rw [← ENat.WithBot.lt_add_one_iff, ← Nat.cast_add_one, localSheafCohomologicalDim_lt_natCast_iff]

/-- The local sheaf cohomological dimension of $X$ equals $\bot$ if and only if $X$ is empty. -/
theorem localSheafCohomologicalDim_eq_bot_iff_isEmpty (X : TopCat.{u}) :
    localSheafCohomologicalDim X = ⊥ ↔ IsEmpty X := by
  rw [← hasLocalSheafCohomologicalDimLT_zero_iff_isEmpty,
    ← localSheafCohomologicalDim_lt_natCast_iff, Nat.cast_zero, WithBot.lt_zero_iff_eq_bot]

/-- Global sheaf cohomological dimension is at most local sheaf cohomological dimension. -/
theorem sheafCohomologicalDim_le_localSheafCohomologicalDim (X : TopCat.{u}) :
    sheafCohomologicalDim X ≤ localSheafCohomologicalDim X :=
  sInf_le_sInf fun _ hd i hi k hk F ↦
    have := hd i hi k hk (⊤ : Opens X) F
    subsingleton_of_addCommGrpIso (F.cohomologyPresheafObjIsoH k isTerminalTop).symm

/-- Along a closed embedding $f : Y \longrightarrow X$, $\mathrm{cd}(Y) \le \mathrm{cd}(X)$. -/
theorem sheafCohomologicalDim_le_of_isClosedEmbedding {Y X : TopCat.{u}} {f : Y ⟶ X}
    (hf : Topology.IsClosedEmbedding f) : sheafCohomologicalDim Y ≤ sheafCohomologicalDim X := by
  refine sInf_le_sInf fun _ hd i hi k hk F ↦ ?_
  let PF := (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F
  have := hd i hi k hk PF
  have := subsingleton_of_addCommGrpIso (PF.cohomologyPresheafObjIsoH k isTerminalTop)
  have hF : Subsingleton (F.H' k ((Opens.map f).obj (⊤ : Opens X))) :=
    subsingleton_of_addCommGrpIso (TauCeti.Topology.cohomologyPushforwardIso f hf F k ⊤).symm
  exact @subsingleton_of_addCommGrpIso _ _ (F.cohomologyPresheafObjIsoH k isTerminalTop).symm hF

/-- Along a closed embedding $f : Y \longrightarrow X$, $\mathrm{lcd}(Y) \le \mathrm{lcd}(X)$. -/
theorem localSheafCohomologicalDim_le_of_isClosedEmbedding {Y X : TopCat.{u}} {f : Y ⟶ X}
    (hf : Topology.IsClosedEmbedding f) :
    localSheafCohomologicalDim Y ≤ localSheafCohomologicalDim X := by
  refine sInf_le_sInf fun _ hd i hi k hk W F ↦ ?_
  obtain ⟨t, ht, hWt⟩ := hf.isEmbedding.isInducing.isOpen_iff.1 W.isOpen
  let W' : Opens X := ⟨t, ht⟩
  have := hd i hi k hk W' ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
  have hF : Subsingleton (F.H' k ((Opens.map f).obj W')) :=
    subsingleton_of_addCommGrpIso (TauCeti.Topology.cohomologyPushforwardIso f hf F k W').symm
  rwa [show (Opens.map f).obj W' = W from Opens.ext hWt] at hF

private lemma over_mk_homOfLE_eq {X : TopCat.{u}} (U : Opens X) (V : Over U) :
    Over.mk (homOfLE (leOfHom V.hom)) = V := by
  cases V with | mk _ right _ => cases right; rfl

private noncomputable def presheafExtRestrictIso {X : TopCat.{u}} (U : Opens X) :
    TauCeti.CategoryTheory.PresheafExtensionByZero.functor (D := AddCommGrpCat.{u}) U ⋙
      (Functor.whiskeringLeft (Over U)ᵒᵖ (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (Over.forget U).op ≅
    𝟭 ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun V ↦ (TauCeti.CategoryTheory.PresheafExtensionByZero.evaluationIso U
        (leOfHom V.unop.hom)).app F ≪≫
        F.mapIso (eqToIso (congrArg op (over_mk_homOfLE_eq U V.unop)).symm))
      (fun {V _} f ↦ by
        have h := TauCeti.CategoryTheory.PresheafExtensionByZero.map_comp_evaluationIso_hom_app
          U F (leOfHom f.unop.left) (leOfHom V.unop.hom)
        dsimp
        rw [show Over.Hom.left f.unop = homOfLE (leOfHom f.unop.left) from Subsingleton.elim _ _,
          reassoc_of% h, Category.assoc]
        congr 1; rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg F.map (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _)))))
    (fun {_ _} α ↦ NatTrans.ext (funext fun V ↦ by
      have h := (TauCeti.CategoryTheory.PresheafExtensionByZero.evaluationIso U
        (leOfHom V.unop.hom)).hom.naturality α
      dsimp at h ⊢; rw [reassoc_of% h, Category.assoc]
      exact congrArg (_ ≫ ·)
        (α.naturality (eqToHom (congrArg op (over_mk_homOfLE_eq U V.unop)).symm)).symm))

private noncomputable def sheafExtRestrictIso {X : TopCat.{u}} (U : Opens X)
    (G' : _root_.CategoryTheory.Sheaf ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}) :
    (((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{u} U).obj
      (((Over.forget U).sheafPullback AddCommGrpCat.{u}
        ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X)).obj G')) ≅ G' := by
  let extAdj : (sheafToPresheaf _ _ ⋙ TauCeti.CategoryTheory.PresheafExtensionByZero.functor U ⋙
      presheafToSheaf _ _) ⊣ (Opens.grothendieckTopology X).overPullback AddCommGrpCat.{u} U :=
    ((TauCeti.CategoryTheory.PresheafExtensionByZero.adjunction U).comp
      (sheafificationAdjunction _ _)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)
  let e1 := ((Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).leftAdjointUniq extAdj
  let e2 := (Over.forget U).pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u}
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology X)
  exact ((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{u} U).mapIso (e1.app G') ≪≫
    (e2.app ((TauCeti.CategoryTheory.PresheafExtensionByZero.functor U).obj G'.obj)).symm ≪≫
    (presheafToSheaf _ _).mapIso ((presheafExtRestrictIso U).app G'.obj) ≪≫
    (sheafificationIso G').symm

private lemma exists_open_sheafH'_iso {X : TopCat.{u}} (U : Opens X)
    (W : Opens (TopCat.of ↥U)) (k : ℕ) (G : (TopCat.of ↥U).Sheaf AddCommGrpCat.{u}) :
    ∃ (E : X.Sheaf AddCommGrpCat.{u}) (V : Opens X), Nonempty (G.H' k W ≅ E.H' k V) := by
  have hp : PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion') := by
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      U.inclusion').leftAdjoint_preservesColimits.{0, 0}
    infer_instance
  have : PreservesFiniteColimits (U.sheafRestrict (C := AddCommGrpCat.{u})) :=
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _
      (U.isOpenEmbedding.sheafPullbackIso (A := AddCommGrpCat.{u})) hp
  have : PreservesFiniteColimits
      ((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{u} U) :=
    preservesFiniteColimits_of_natIso (U.sheafRestrictSheafEquivOver (A := AddCommGrpCat.{u}))
  have : ((Opens.grothendieckTopology X).overPullback AddCommGrpCat.{u} U).Additive :=
    { map_add := rfl }
  let J := Opens.grothendieckTopology X
  let G' := U.sheafEquivOver.inverse.obj G
  let E := ((Over.forget U).sheafPullback AddCommGrpCat.{u} (J.over U) J).obj G'
  let V₀ : Over U := U.overEquivalence.inverse.obj W
  let adj := (Over.forget U).sheafAdjunctionContinuous AddCommGrpCat.{u} (J.over U) J
  have : HasExt.{u} (_root_.CategoryTheory.Sheaf (J.over U) AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasExt _
  let e1 : G.H' k W ≅ (U.sheafEquivOver.functor.obj G').H' k W :=
    ((_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor _ k ⋙
      (evaluation _ _).obj (op W)).mapIso (U.sheafEquivOver.counitIso.app G)).symm
  let e2 := cohomologyPresheafObjIsoSheafCongr (J.over U)
    (Opens.grothendieckTopology (TopCat.of ↥U)) U.overEquivalence G' k W
  let e3 := ((_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor _ k ⋙
    (evaluation _ _).obj (op V₀)).mapIso (sheafExtRestrictIso U G')).symm
  let e4 : (J.overPullback AddCommGrpCat.{u} U |>.obj E).H' k V₀ ≅ E.H' k V₀.left := by
    rw [sheafH'_eq, sheafH'_eq]
    exact adj.extEquiv.symm.toAddCommGrpIso ≪≫
      (((Abelian.extFunctor k).mapIso
        (GrothendieckTopology.sheafPullbackFreeYonedaIso J U V₀).symm.op).app E)
  exact ⟨E, V₀.left, ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩⟩

/-- For every open subset $U \subseteq X$, $\mathrm{lcd}(U) \le \mathrm{lcd}(X)$. -/
theorem localSheafCohomologicalDim_open_le {X : TopCat.{u}} (U : Opens X) :
    localSheafCohomologicalDim (TopCat.of ↥U) ≤ localSheafCohomologicalDim X := by
  refine sInf_le_sInf fun _ hd i hi k hk W G ↦ ?_
  obtain ⟨E, V, ⟨e⟩⟩ := exists_open_sheafH'_iso U W k G
  have := hd i hi k hk V E; exact subsingleton_of_addCommGrpIso e

/-- For every open subset $U \subseteq X$, $\mathrm{cd}(U) \le \mathrm{lcd}(X)$. -/
theorem sheafCohomologicalDim_open_le_localSheafCohomologicalDim {X : TopCat.{u}} (U : Opens X) :
    sheafCohomologicalDim (TopCat.of ↥U) ≤ localSheafCohomologicalDim X :=
  (sheafCohomologicalDim_le_localSheafCohomologicalDim (TopCat.of ↥U)).trans
    (localSheafCohomologicalDim_open_le U)

/-- Local sheaf cohomological dimension is bounded by the supremum of sheaf flasque dimensions. -/
theorem localSheafCohomologicalDim_le_iSup_flasqueDim (X : TopCat.{u}) :
    localSheafCohomologicalDim X ≤
      ⨆ F : X.Sheaf AddCommGrpCat.{u}, PaperLib.CategoryTheory.Sheaf.flasqueDim F := by
  refine withBotENat_le_iff.2 ⟨fun hN ↦ ?_, fun n hn ↦ ?_⟩
  · rw [iSup_eq_bot] at hN; rw [localSheafCohomologicalDim_eq_bot_iff_isEmpty]
    refine ⟨fun x ↦ ?_⟩
    classical
    let F := skyscraperSheaf (X := X) x (AddCommGrpCat.of (ULift.{u} ℤ))
    have hZ := (PaperLib.CategoryTheory.Sheaf.flasqueDim_eq_bot_iff F).1 (hN F)
    have hsub := AddCommGrpCat.subsingleton_of_isZero
      (((sheafToPresheaf _ _).map_isZero hZ).obj (op (⊤ : Opens X)))
    exact not_subsingleton_skyscraperSheaf_top x hsub
  · rw [iSup_le_iff] at hn
    exact (localSheafCohomologicalDim_le_natCast_iff X n).2 fun _ hk U F ↦
      ((PaperLib.CategoryTheory.Sheaf.flasqueDim_le_natCast_iff F n).1
        (hn F)).subsingleton_H' hk U

/-- If `HasLocalSheafCohomologicalDimLE X n`, every abelian sheaf on $X$ has flasque dimension
at most $n + 1$. -/
theorem HasLocalSheafCohomologicalDimLE.hasFlasqueDimLE_succ {X : TopCat.{u}} {n : ℕ}
    (hX : HasLocalSheafCohomologicalDimLE X n) (F : X.Sheaf AddCommGrpCat.{u}) :
    PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLE F (n + 1) := by
  intro k hk U V i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show n + 1 + 1 + m = (n + m) + 2 by omega]
  exact _root_.CategoryTheory.Sheaf.relativeH'.subsingleton_add_two F i
    (hX (n + m + 1) (by omega) U F) (hX (n + m + 2) (by omega) V F)

/-- The supremum of flasque dimensions of abelian sheaves on $X$ is at most
`localSheafCohomologicalDim X + 1`. -/
theorem iSup_flasqueDim_le_localSheafCohomologicalDim_add_one (X : TopCat.{u}) :
    (⨆ F : X.Sheaf AddCommGrpCat.{u}, PaperLib.CategoryTheory.Sheaf.flasqueDim F) ≤
      localSheafCohomologicalDim X + 1 := by
  refine iSup_le fun F ↦ withBotENat_le_iff.2 ⟨fun hbot ↦ ?_, fun m hm ↦ ?_⟩
  · cases hd : localSheafCohomologicalDim X with
    | bot =>
      have := (localSheafCohomologicalDim_eq_bot_iff_isEmpty X).1 hd
      exact (PaperLib.CategoryTheory.Sheaf.flasqueDim_eq_bot_iff F).2 (isZero_sheaf_of_isEmpty F)
    | coe a => rw [hd] at hbot; exact absurd hbot (by simp [← WithBot.coe_one, ← WithBot.coe_add])
  · rcases m with _ | n
    · rw [Nat.cast_zero, ENat.WithBot.add_one_le_zero_iff,
        localSheafCohomologicalDim_eq_bot_iff_isEmpty] at hm
      exact le_of_eq_of_le
        ((PaperLib.CategoryTheory.Sheaf.flasqueDim_eq_bot_iff F).2
          (isZero_sheaf_of_isEmpty F)) bot_le
    · rw [Nat.cast_add_one, ENat.WithBot.add_le_add_one_right_iff,
        localSheafCohomologicalDim_le_natCast_iff] at hm
      exact (PaperLib.CategoryTheory.Sheaf.flasqueDim_le_natCast_iff F (n + 1)).2
        (hm.hasFlasqueDimLE_succ F)

/-- Under `HasLocalSheafCohomologicalDimLE X n`, $F$ has flasque dimension $\le n$ iff all
degree-$n$ cohomology restrictions $H^n(V, F) \to H^n(U, F)$ along open inclusions are
surjective. -/
theorem HasLocalSheafCohomologicalDimLE.hasFlasqueDimLE_iff_surjective {X : TopCat.{u}} {n : ℕ}
    (hX : HasLocalSheafCohomologicalDimLE X n) (F : X.Sheaf AddCommGrpCat.{u}) :
    PaperLib.CategoryTheory.Sheaf.HasFlasqueDimLE F n ↔
      ∀ ⦃U V : Opens X⦄ (i : U ⟶ V), Function.Surjective ((F.cohomologyPresheaf n).map i.op) := by
  constructor
  · intro hF U V i y
    exact (_root_.CategoryTheory.Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i
      (Nat.add_comm 1 n) y).1 ((hF (n + 1) le_rfl i).elim _ _)
  · intro hsurj k hk U V i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rcases m with _ | m
    · rw [Nat.add_zero]
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := (_root_.CategoryTheory.Sheaf.relativeH'.exact_δ_toH' F i
        (Nat.add_comm 1 n) x).1 ((hX (n + 1) le_rfl V F).elim _ _)
      obtain ⟨z, rfl⟩ := hsurj i y
      exact (_root_.CategoryTheory.Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F i
        (Nat.add_comm 1 n)).apply_apply_eq_zero z
    · exact hX.hasFlasqueDimLE_succ F (n + 1 + (m + 1)) (by omega) i

end SpaceCohomologicalDimension

section BoolWitnesses

/-- Every sheaf of abelian groups on the discrete two-point space `TopCat.of Bool` is flasque. -/
theorem isFlasque_sheaf_bool_obj (F : (TopCat.of Bool).Sheaf AddCommGrpCat.{0}) :
    TopCat.Presheaf.IsFlasque F.obj := by
  refine TopCat.Sheaf.isFlasque_of_locally_flasque F fun x ↦
    ⟨⟨{x}, isOpen_discrete _⟩, rfl, fun U V hUV hVW ↦ ?_⟩
  by_cases hU : x ∈ U
  · have hEq : U = V := by ext y; exact ⟨fun hy ↦ hUV hy, fun hy ↦ hVW hy ▸ hU⟩
    refine fun s ↦ ⟨F.obj.map (homOfLE hEq.symm.le).op s, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      show (homOfLE hEq.symm.le).op ≫ (homOfLE hUV).op = 𝟙 (op U) from Subsingleton.elim _ _,
      F.obj.map_id]
    rfl
  · have hUbot : U = ⊥ := by
      ext y; simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hyU ↦ hU (hVW (hUV hyU) ▸ hyU)
    have hz := (TopCat.Sheaf.isTerminalOfEqEmpty F hUbot).isZero
    exact fun _ ↦ ⟨0, (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _⟩

/-- On the discrete two-point space `TopCat.of Bool`, `localSheafCohomologicalDim = 0`. -/
theorem localSheafCohomologicalDim_bool : localSheafCohomologicalDim (TopCat.of Bool) = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_zero, localSheafCohomologicalDim_le_natCast_iff]
    exact fun _ hk U F ↦
      ((PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_zero_iff_isFlasque F).2
        (isFlasque_sheaf_bool_obj F)).subsingleton_H' hk U
  · rw [← not_lt, WithBot.lt_zero_iff_eq_bot, localSheafCohomologicalDim_eq_bot_iff_isEmpty]
    exact not_isEmpty_of_nonempty Bool

/-- On the discrete two-point space `TopCat.of Bool`, `sheafCohomologicalDim = 0`. -/
theorem sheafCohomologicalDim_bool : sheafCohomologicalDim (TopCat.of Bool) = 0 := by
  refine le_antisymm
    ((sheafCohomologicalDim_le_localSheafCohomologicalDim _).trans
      localSheafCohomologicalDim_bool.le) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot, sheafCohomologicalDim_eq_bot_iff_isEmpty]
  exact not_isEmpty_of_nonempty Bool

end BoolWitnesses

end PaperLib.TopCat

namespace PaperLib.CategoryTheory.Sheaf

/-- On `TopCat.of Bool`, the integral skyscraper sheaf supported at `true` has flasque dimension
$0$. -/
theorem flasqueDim_skyscraperSheaf_bool_true
    [(U : Opens (TopCat.of Bool)) → Decidable (true ∈ U)] :
    flasqueDim
      (skyscraperSheaf (X := TopCat.of Bool) true (AddCommGrpCat.of (ULift.{0} ℤ))) = 0 := by
  rw [flasqueDim_eq_zero_iff]
  refine ⟨TauCeti.Topology.isFlasque_skyscraperSheaf (X := TopCat.of Bool) true
      (AddCommGrpCat.of (ULift.{0} ℤ)), fun hZ ↦ ?_⟩
  have hsub := AddCommGrpCat.subsingleton_of_isZero
    (((sheafToPresheaf _ _).map_isZero hZ).obj (op (⊤ : Opens (TopCat.of Bool))))
  exact PaperLib.TopCat.not_subsingleton_skyscraperSheaf_top (X := TopCat.of Bool) true hsub

end PaperLib.CategoryTheory.Sheaf
