module

public import Mathlib.Order.Irreducible
public import TauCeti.GroupTheory.GroupAlgGeom.EquationallyNoetherian
public import TauCeti.GroupTheory.GroupAlgGeom.Zariski

import TauCeti.GroupTheory.GroupAlgGeom.Irreducible.Components
import TauCeti.GroupTheory.GroupAlgGeom.Separated

/-!
# Radical Ideals, Prime Ideals, and Radical Decomposition over Groups

Given a coefficient group homomorphism $\iota : G \to H$ and a variable type $X$, the $H$-radical
$S \mapsto \mathrm{Rad}_H(S) = I_H(V_H(S))$ on subsets of $G[X] = G * F(X)$ restricts to a closure
operator on `Subgroup (GX G X)`. Its closed elements are the *$H$-radical ideals* of $G[X]$:
subgroups $N \le G[X]$ satisfying $\mathrm{Rad}_H(N) = N$ (automatically normal in $G[X]$, and
characterized among normal subgroups by separation of $(G[X]/N, \kappa_N)$ by $(H, \iota)$).

This module develops the lattice, Galois-theoretic, domain-theoretic, prime-ideal, and chain
condition theory of $H$-radical ideals at full universe-polymorphic generality:

1. **$H$-radical ideals and the radical closure operator**: `IsRadicalIdeal`, equivalences with
   $\mathrm{Rad}_H(N) \le N$, vanishing ideals $I_H(Y)$, and quotient separation, intersection
   closure, `radClosureOperator`, and the complete lattice `RadicalIdeal`.
2. **Antitone Galois order isomorphism**: `locusOrderIsoRadicalIdealDual` identifying algebraic loci
   $\{A \subseteq H^X \mid V_H(I_H(A)) = A\}$ order-anti-isomorphically with `RadicalIdeal ι X`.
3. **Normal intersection loci and commutator radicals over $G$-domains**: containment of
   $U(N_1, N_2)$ in $N_1 \cap N_2$ for normal subgroups,
   $V_H(N_1 \cap N_2) = V_H(N_1) \cup V_H(N_2)$ and
   $\mathrm{Rad}_H(U(S, T)) = \mathrm{Rad}_H(S) \cap \mathrm{Rad}_H(T)$ over $G$-domains, and
   nontrivial-coefficient properness $V_H(N) \ne \emptyset \iff N \ne \top$.
4. **Prime ($H$-irreducible) radical ideals**: `IsPrimeIdeal`, meet-irreducibility comparison, and
   the four-way equivalence (`isPrimeIdeal_tfae`) over $G$-domains with nontrivial coefficients.
5. **ACC characterization and irredundant radical decomposition**: equivalence of
   `IsEquationallyNoetherian ι` with `WellFoundedGT (RadicalIdeal ι X)` for finite $X$, and finite
   irredundant decompositions $\mathrm{Rad}_H(S) = \bigcap_{i=1}^m P_i$ into pairwise incomparable
   discriminated (and, over domains, prime) radical ideals.
6. **Non-vacuity witnesses**: rank-two free-group examples separating normal subgroups from radical
   ideals and proper radical ideals from prime ideals.

## Main declarations

* `PaperLib.GroupAlgGeom.IsRadicalIdeal`: predicate $\mathrm{Rad}_\iota(N) = N$ on subgroups of
  `GX G X`.
* `PaperLib.GroupAlgGeom.radClosureOperator`: bundled `ClosureOperator (Subgroup (GX G X))`
  sending $N$ to $\mathrm{Rad}_\iota(N)$.
* `PaperLib.GroupAlgGeom.RadicalIdeal`: closed elements `(radClosureOperator ι X).Closeds`,
  forming a `CompleteLattice`.
* `PaperLib.GroupAlgGeom.locusOrderIsoRadicalIdealDual`: order isomorphism
  `{A : Set (X → H) // V ι (I ι A) = A} ≃o (RadicalIdeal ι X)ᵒᵈ`.
* `PaperLib.GroupAlgGeom.V_inf_eq_union_of_normal`,
  `PaperLib.GroupAlgGeom.Rad_unionEquations`: normal-intersection union locus and commutator
  radical laws over a `G`-domain.
* `PaperLib.GroupAlgGeom.IsPrimeIdeal`, `PaperLib.GroupAlgGeom.isPrimeIdeal_tfae`: $H$-prime
  radical ideals and their four-way equivalence over $G$-domains with nontrivial coefficient image.
* `PaperLib.GroupAlgGeom.isEquationallyNoetherian_iff_wellFoundedGT_radicalIdeal`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_iff_forall_finite_wellFoundedGT`: ascending chain
  condition characterizations of equational Noetherianity.
* `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.exists_discriminated_iInf_eq_Rad`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.exists_primeIdeal_iInf_eq_Rad`: irredundant
  finite discriminated and prime radical decompositions.

## References

* Gilbert Baumslag, Alexei Myasnikov, and Vladimir Remeslennikov, *Algebraic Geometry over Groups
  I. Algebraic Sets and Ideal Theory*, J. Algebra **219** (1999), 16–79,
  doi:10.1006/jabr.1999.7881.
* Serge Lang, *Algebra*, rev. 3rd ed., Springer, New York (2002), doi:10.1007/978-1-4613-0041-0.
* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin (1977),
  ISBN 3540076425.
-/

public section

namespace PaperLib.GroupAlgGeom

open TauCeti.GroupAlgGeom Monoid.Coprod Subgroup
open scoped commutatorElement

/-! ### $H$-radical subgroups and the radical closure operator -/

section RadicalIdeal

variable {G H X : Type*} [Group G] [Group H]

/-- A subgroup $N \le G[X]$ is an $H$-radical ideal relative to $\iota : G \to^* H$ if it coincides
with its $H$-radical $\mathrm{Rad}_\iota(N)$. -/
@[expose]
def IsRadicalIdeal (ι : G →* H) (N : Subgroup (GX G X)) : Prop :=
  Rad ι (N : Set (GX G X)) = N

/-- Definitional expansion of `IsRadicalIdeal`. -/
theorem isRadicalIdeal_def (ι : G →* H) (N : Subgroup (GX G X)) :
    IsRadicalIdeal ι N ↔ Rad ι (N : Set (GX G X)) = N := Iff.rfl

variable {ι : G →* H}

/-- An $H$-radical ideal equals its $H$-radical. -/
theorem IsRadicalIdeal.Rad_eq {N : Subgroup (GX G X)} (h : IsRadicalIdeal ι N) :
    Rad ι (N : Set (GX G X)) = N := h

/-- Every $H$-radical ideal of $G[X]$ is a normal subgroup of $G[X]$. -/
theorem IsRadicalIdeal.normal {N : Subgroup (GX G X)} (h : IsRadicalIdeal ι N) :
    N.Normal := h ▸ inferInstance

/-- A subgroup $N \le G[X]$ is an $H$-radical ideal if and only if $\mathrm{Rad}_\iota(N) \le N$. -/
theorem isRadicalIdeal_iff_Rad_le {N : Subgroup (GX G X)} :
    IsRadicalIdeal ι N ↔ Rad ι (N : Set (GX G X)) ≤ N :=
  ⟨fun h ↦ h.le, fun h ↦ h.antisymm (subset_Rad _)⟩

/-- A subgroup $N \le G[X]$ is an $H$-radical ideal if and only if $N = I_\iota(Y)$ for some point
set $Y \subseteq H^X$. -/
theorem isRadicalIdeal_iff_exists_I {N : Subgroup (GX G X)} :
    IsRadicalIdeal ι N ↔ ∃ Y : Set (X → H), N = I ι Y := by
  refine ⟨fun h ↦ ⟨V ι (N : Set (GX G X)), ?_⟩, ?_⟩
  · rw [← Rad_def, h.Rad_eq]
  · rintro ⟨Y, rfl⟩
    rw [isRadicalIdeal_def, Rad_def, I_V_I]

/-- A normal subgroup $N \trianglelefteq G[X]$ is an $H$-radical ideal if and only if the quotient
$(G[X]/N, \kappa_N)$ is separated by $(H, \iota)$. -/
theorem isRadicalIdeal_iff_isSeparatedBy (N : Subgroup (GX G X)) [N.Normal] :
    IsRadicalIdeal ι N ↔ IsSeparatedBy (GX.quotientCoeff N) ι :=
  (GX.isSeparatedBy_quotientCoeff_iff N).symm

/-- An arbitrary subgroup $N \le G[X]$ is an $H$-radical ideal if and only if $N$ is normal in
$G[X]$ and $(G[X]/N, \kappa_N)$ is separated by $(H, \iota)$. -/
theorem isRadicalIdeal_iff_normal_and_isSeparatedBy {N : Subgroup (GX G X)} :
    IsRadicalIdeal ι N ↔
      ∃ hN : N.Normal,
        have := hN
        IsSeparatedBy (GX.quotientCoeff N) ι :=
  ⟨fun h ↦ ⟨h.normal,
      have := h.normal
      (isRadicalIdeal_iff_isSeparatedBy N).1 h⟩,
    fun ⟨hN, hsep⟩ ↦ by
      have := hN
      exact (isRadicalIdeal_iff_isSeparatedBy N).2 hsep⟩

/-- Four-way equivalence characterizing $H$-radical ideals among subgroups $N \le G[X]$:
(1) `IsRadicalIdeal ι N`, (2) `Rad ι N ≤ N`, (3) `∃ Y, N = I ι Y`, and (4) normality of $N$
together with separation of `GX.quotientCoeff N` by `ι`. -/
theorem isRadicalIdeal_tfae (N : Subgroup (GX G X)) :
    List.TFAE
      [IsRadicalIdeal ι N,
        Rad ι (N : Set (GX G X)) ≤ N,
        ∃ Y : Set (X → H), N = I ι Y,
        ∃ hN : N.Normal,
          have := hN
          IsSeparatedBy (GX.quotientCoeff N) ι] := by
  refine List.tfae_of_forall (b := IsRadicalIdeal ι N) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isRadicalIdeal_iff_Rad_le.symm
  · exact isRadicalIdeal_iff_exists_I.symm
  · exact isRadicalIdeal_iff_normal_and_isSeparatedBy.symm

/-- The $H$-radical of any equation system $S \subseteq G[X]$ is an $H$-radical ideal. -/
@[simp] theorem isRadicalIdeal_Rad (S : Set (GX G X)) : IsRadicalIdeal ι (Rad ι S) := Rad_Rad S

/-- The vanishing ideal $I_\iota(Y)$ of any point set $Y \subseteq H^X$ is an $H$-radical ideal. -/
@[simp]
theorem isRadicalIdeal_I (Y : Set (X → H)) : IsRadicalIdeal ι (I ι Y) := by
  rw [isRadicalIdeal_def, Rad_def, I_V_I]

/-- The whole group $\top = G[X]$ is unconditionally an $H$-radical ideal. -/
@[simp]
theorem isRadicalIdeal_top : IsRadicalIdeal ι (⊤ : Subgroup (GX G X)) :=
  eq_top_iff.2 fun w _ ↦ mem_Rad.2 fun _ hv ↦ mem_V.1 hv w trivial

/-- Binary intersection of $H$-radical ideals is an $H$-radical ideal. -/
theorem IsRadicalIdeal.inf {N₁ N₂ : Subgroup (GX G X)}
    (h₁ : IsRadicalIdeal ι N₁) (h₂ : IsRadicalIdeal ι N₂) :
    IsRadicalIdeal ι (N₁ ⊓ N₂) :=
  isRadicalIdeal_iff_Rad_le.2
    (le_inf ((Rad_monotone ι Set.inter_subset_left).trans h₁.le)
      ((Rad_monotone ι Set.inter_subset_right).trans h₂.le))

/-- Indexed intersection of any family of $H$-radical ideals is an $H$-radical ideal. -/
theorem IsRadicalIdeal.iInf {κ : Sort*} {f : κ → Subgroup (GX G X)}
    (hf : ∀ i, IsRadicalIdeal ι (f i)) :
    IsRadicalIdeal ι (⨅ i, f i) :=
  isRadicalIdeal_iff_Rad_le.2
    (le_iInf fun i ↦ (Rad_monotone ι (SetLike.coe_subset_coe.2 (iInf_le f i))).trans (hf i).le)

/-- Arbitrary setwise infimum of $H$-radical ideals is an $H$-radical ideal. -/
theorem IsRadicalIdeal.sInf {𝒜 : Set (Subgroup (GX G X))}
    (h𝒜 : ∀ N ∈ 𝒜, IsRadicalIdeal ι N) :
    IsRadicalIdeal ι (sInf 𝒜) :=
  isRadicalIdeal_iff_Rad_le.2
    (le_sInf fun N hN ↦ (Rad_monotone ι (SetLike.coe_subset_coe.2 (sInf_le hN))).trans
      (h𝒜 N hN).le)

/-- The $H$-radical operation $N \mapsto \mathrm{Rad}_\iota(N)$ bundled as a `ClosureOperator` on
the subgroup lattice `Subgroup (GX G X)`. -/
@[expose]
def radClosureOperator (ι : G →* H) (X : Type*) : ClosureOperator (Subgroup (GX G X)) where
  toFun N := Rad ι (N : Set (GX G X))
  monotone' _ _ h := Rad_monotone ι h
  le_closure' N := subset_Rad _
  idempotent' N := Rad_Rad _

/-- Definitional expansion of `radClosureOperator`. -/
theorem radClosureOperator_def (ι : G →* H) (X : Type*) :
    radClosureOperator ι X =
      { toFun := fun N ↦ Rad ι (N : Set (GX G X))
        monotone' := fun _ _ h ↦ Rad_monotone ι h
        le_closure' := fun N ↦ subset_Rad _
        idempotent' := fun N ↦ Rad_Rad _ } :=
  rfl

/-- Applying `radClosureOperator ι X` to a subgroup returns its $H$-radical. -/
@[simp] theorem radClosureOperator_apply (ι : G →* H) (X : Type*) (N : Subgroup (GX G X)) :
    radClosureOperator ι X N = Rad ι (N : Set (GX G X)) := rfl

/-- A subgroup is closed for `radClosureOperator ι X` if and only if it is an $H$-radical ideal. -/
@[simp] theorem isClosed_radClosureOperator_iff {N : Subgroup (GX G X)} :
    (radClosureOperator ι X).IsClosed N ↔ IsRadicalIdeal ι N := Iff.rfl

/-- A subgroup $N \le G[X]$ lies in the underlying subgroup range of
`(radClosureOperator ι X).Closeds` if and only if $N$ is an $H$-radical ideal. -/
theorem mem_radClosureOperator_closeds_iff {N : Subgroup (GX G X)} :
    N ∈ Set.range ((↑) : (radClosureOperator ι X).Closeds → Subgroup (GX G X)) ↔
      IsRadicalIdeal ι N :=
  ⟨by rintro ⟨J, rfl⟩; exact J.2, fun h ↦ ⟨⟨N, h⟩, rfl⟩⟩

/-- The poset and complete lattice $\mathcal{I}_{\mathrm{rad}}(\iota, X)$ of $H$-radical ideals of
$G[X]$, defined as the closed elements `(radClosureOperator ι X).Closeds`. -/
abbrev RadicalIdeal (ι : G →* H) (X : Type*) := (radClosureOperator ι X).Closeds

namespace RadicalIdeal

/-- Complete lattice structure on `RadicalIdeal ι X` lifted along the Galois insertion of
`radClosureOperator ι X`, in which infima are subgroup intersections and suprema are radicals of
subgroup joins. -/
instance instCompleteLattice (ι : G →* H) (X : Type*) :
    CompleteLattice (RadicalIdeal ι X) :=
  (radClosureOperator ι X).gi.liftCompleteLattice

/-- Every bundled $H$-radical ideal is normal as a subgroup of $G[X]$. -/
instance instNormal (J : RadicalIdeal ι X) : (J : Subgroup (GX G X)).Normal :=
  IsRadicalIdeal.normal J.2

/-- The underlying subgroup of `J : RadicalIdeal ι X` satisfies `IsRadicalIdeal ι`. -/
theorem isRadicalIdeal (J : RadicalIdeal ι X) : IsRadicalIdeal ι (J : Subgroup (GX G X)) := J.2

/-- Taking the $H$-radical of the underlying subgroup of a bundled `RadicalIdeal` leaves it
unchanged. -/
@[simp] theorem Rad_coe (J : RadicalIdeal ι X) :
    Rad ι ((J : Subgroup (GX G X)) : Set (GX G X)) = (J : Subgroup (GX G X)) := J.2

/-- Bundled $H$-radical ideal $\mathrm{Rad}_\iota(S)$ generated by a system $S \subseteq G[X]$. -/
@[expose] def ofSet (ι : G →* H) (S : Set (GX G X)) : RadicalIdeal ι X :=
  ⟨Rad ι S, isRadicalIdeal_Rad (ι := ι) S⟩

/-- Definitional expansion of `RadicalIdeal.ofSet`. -/
theorem ofSet_def (ι : G →* H) (S : Set (GX G X)) :
    ofSet ι S = ⟨Rad ι S, isRadicalIdeal_Rad (ι := ι) S⟩ := by rfl

/-- Underlying subgroup of `RadicalIdeal.ofSet ι S`. -/
theorem coe_ofSet (ι : G →* H) (S : Set (GX G X)) :
    (ofSet ι S : Subgroup (GX G X)) = Rad ι S := by rfl

/-- The top element of `RadicalIdeal ι X` has underlying subgroup $\top = G[X]$. -/
theorem coe_top : ((⊤ : RadicalIdeal ι X) : Subgroup (GX G X)) = ⊤ := rfl

/-- The bottom element of `RadicalIdeal ι X` is $\mathrm{Rad}_\iota(\bot) = I_\iota(H^X)$. -/
theorem coe_bot : ((⊥ : RadicalIdeal ι X) : Subgroup (GX G X)) =
    Rad ι ((⊥ : Subgroup (GX G X)) : Set (GX G X)) := by rfl

/-- Binary meet in `RadicalIdeal ι X` coincides with subgroup intersection. -/
theorem coe_inf (J₁ J₂ : RadicalIdeal ι X) :
    ((J₁ ⊓ J₂ : RadicalIdeal ι X) : Subgroup (GX G X)) = (J₁ : Subgroup (GX G X)) ⊓ J₂ := rfl

/-- Indexed infimum in `RadicalIdeal ι X` coincides with indexed subgroup intersection. -/
theorem coe_iInf {κ : Sort*} (f : κ → RadicalIdeal ι X) :
    ((⨅ i, f i : RadicalIdeal ι X) : Subgroup (GX G X)) =
      ⨅ i, (f i : Subgroup (GX G X)) := by
  change sInf (Subtype.val '' Set.range f) = ⨅ i, (f i : Subgroup (GX G X))
  rw [sInf_image, iInf_range]

/-- Setwise infimum in `RadicalIdeal ι X` coincides with subgroup `sInf` of the image. -/
theorem coe_sInf (𝒮 : Set (RadicalIdeal ι X)) :
    ((sInf 𝒮 : RadicalIdeal ι X) : Subgroup (GX G X)) =
      sInf (Subtype.val '' 𝒮) := rfl

/-- Binary join in `RadicalIdeal ι X` is the $H$-radical of the subgroup join. -/
theorem coe_sup (J₁ J₂ : RadicalIdeal ι X) : ((J₁ ⊔ J₂ : RadicalIdeal ι X) : Subgroup (GX G X)) =
    Rad ι (((J₁ : Subgroup (GX G X)) ⊔ J₂ : Subgroup (GX G X)) : Set (GX G X)) := by rfl

/-- Indexed supremum in `RadicalIdeal ι X` is the $H$-radical of the indexed subgroup join. -/
theorem coe_iSup {κ : Sort*} (f : κ → RadicalIdeal ι X) :
    ((⨆ i, f i : RadicalIdeal ι X) : Subgroup (GX G X)) =
      Rad ι ((⨆ i, (f i : Subgroup (GX G X)) : Subgroup (GX G X)) : Set (GX G X)) := by
  change Rad ι ((sSup (Subtype.val '' Set.range f) : Subgroup (GX G X)) : Set (GX G X)) = _
  rw [sSup_image, iSup_range]

end RadicalIdeal

end RadicalIdeal

/-! ### Antitone Galois order isomorphism between algebraic loci and radical ideals -/

section GaloisOrderIso

variable {G H X : Type*} [Group G] [Group H]

/-- Antitone Galois order isomorphism $\mathcal{A}(\iota, X) \simeq_o
\mathcal{I}_{\mathrm{rad}}(\iota, X)^{\mathrm{op}}$ between algebraic loci
$\{A \subseteq H^X \mid V_\iota(I_\iota(A)) = A\}$ ordered by inclusion and the order dual of
`RadicalIdeal ι X`, sending $A \mapsto I_\iota(A)$ with inverse $N \mapsto V_\iota(N)$. -/
def locusOrderIsoRadicalIdealDual (ι : G →* H) (X : Type*) :
    {A : Set (X → H) // V ι (I ι A) = A} ≃o (RadicalIdeal ι X)ᵒᵈ where
  toFun A := OrderDual.toDual ⟨I ι A.1, isRadicalIdeal_I (ι := ι) A.1⟩
  invFun N := ⟨V ι ((OrderDual.ofDual N : RadicalIdeal ι X) : Subgroup (GX G X)), V_I_V _⟩
  left_inv A := Subtype.ext A.2
  right_inv N := OrderDual.ofDual.injective
    (Subtype.ext ((Rad_def _).symm.trans (OrderDual.ofDual N).2))
  map_rel_iff' {A₁ A₂} := by
    change (I ι A₂.1 : Subgroup (GX G X)) ≤ I ι A₁.1 ↔ A₁.1 ⊆ A₂.1
    refine ⟨fun h ↦ ?_, fun h ↦ I_antitone ι h⟩
    rw [← A₁.2, ← A₂.2]
    exact V_antitone ι h

/-- Definitional expansion of `locusOrderIsoRadicalIdealDual` on an algebraic locus `A`. -/
theorem locusOrderIsoRadicalIdealDual_def (ι : G →* H) (X : Type*)
    (A : {A : Set (X → H) // V ι (I ι A) = A}) :
    locusOrderIsoRadicalIdealDual ι X A =
      OrderDual.toDual ⟨I ι A.1, isRadicalIdeal_I (ι := ι) A.1⟩ := by
  rfl

/-- Underlying subgroup of the image of an algebraic locus under `locusOrderIsoRadicalIdealDual`. -/
@[simp]
theorem locusOrderIsoRadicalIdealDual_apply (ι : G →* H) (X : Type*)
    (A : {A : Set (X → H) // V ι (I ι A) = A}) :
    ((OrderDual.ofDual (locusOrderIsoRadicalIdealDual ι X A) : RadicalIdeal ι X) :
      Subgroup (GX G X)) = I ι A.1 := by
  rfl

/-- Underlying point set of the image of a dual radical ideal under the inverse of
`locusOrderIsoRadicalIdealDual`. -/
@[simp]
theorem locusOrderIsoRadicalIdealDual_symm_apply (ι : G →* H) (X : Type*)
    (N : (RadicalIdeal ι X)ᵒᵈ) :
    ((locusOrderIsoRadicalIdealDual ι X).symm N : Set (X → H)) =
      V ι (((OrderDual.ofDual N : RadicalIdeal ι X) : Subgroup (GX G X)) : Set (GX G X)) := by
  rfl

variable {ι : G →* H}

/-- If $N_2$ is an $H$-radical ideal, then for any subgroup $N_1 \le G[X]$, $N_1 \le N_2$ holds if
and only if $V_\iota(N_2) \subseteq V_\iota(N_1)$. -/
theorem IsRadicalIdeal.le_iff_V_subset_V {N₁ N₂ : Subgroup (GX G X)}
    (h₂ : IsRadicalIdeal ι N₂) :
    N₁ ≤ N₂ ↔ V ι (N₂ : Set (GX G X)) ⊆ V ι (N₁ : Set (GX G X)) := by
  refine ⟨fun h ↦ V_antitone ι h, fun h ↦ ?_⟩
  calc
    N₁ ≤ Rad ι (N₁ : Set (GX G X)) := subset_Rad _
    _ = I ι (V ι (N₁ : Set (GX G X))) := Rad_def _
    _ ≤ I ι (V ι (N₂ : Set (GX G X))) := I_antitone ι h
    _ = Rad ι (N₂ : Set (GX G X)) := (Rad_def _).symm
    _ = N₂ := h₂.Rad_eq

/-- Two $H$-radical ideals $N_1, N_2 \le G[X]$ are equal if and only if their solution loci
$V_\iota(N_1)$ and $V_\iota(N_2)$ coincide in $H^X$. -/
theorem IsRadicalIdeal.eq_iff_V_eq {N₁ N₂ : Subgroup (GX G X)}
    (h₁ : IsRadicalIdeal ι N₁) (h₂ : IsRadicalIdeal ι N₂) :
    N₁ = N₂ ↔ V ι (N₁ : Set (GX G X)) = V ι (N₂ : Set (GX G X)) := by
  rw [le_antisymm_iff, h₂.le_iff_V_subset_V, h₁.le_iff_V_subset_V,
    Set.Subset.antisymm_iff, and_comm]

/-- Order-reversing inclusion criterion on `RadicalIdeal ι X`: $J_1 \le J_2$ if and only if
$V_\iota(J_2) \subseteq V_\iota(J_1)$. -/
theorem RadicalIdeal.le_iff_V_subset_V (J₁ J₂ : RadicalIdeal ι X) :
    J₁ ≤ J₂ ↔
      V ι ((J₂ : Subgroup (GX G X)) : Set (GX G X)) ⊆
        V ι ((J₁ : Subgroup (GX G X)) : Set (GX G X)) :=
  J₂.isRadicalIdeal.le_iff_V_subset_V

/-- Two bundled $H$-radical ideals coincide if and only if their solution loci coincide. -/
theorem RadicalIdeal.eq_iff_V_eq (J₁ J₂ : RadicalIdeal ι X) :
    J₁ = J₂ ↔
      V ι ((J₁ : Subgroup (GX G X)) : Set (GX G X)) =
        V ι ((J₂ : Subgroup (GX G X)) : Set (GX G X)) := by
  rw [← Subtype.coe_inj]
  exact J₁.isRadicalIdeal.eq_iff_V_eq J₂.isRadicalIdeal

end GaloisOrderIso

/-! ### Normal intersection loci and commutator radical law over $G$-domains -/

section DomainIntersection

variable {G H X : Type*} [Group G] [Group H] {ι : G →* H}

/-- For any two normal subgroups $N_1, N_2 \trianglelefteq G[X]$, the coefficient-conjugated
commutator system $U(N_1, N_2)$ is contained in $N_1 \cap N_2$. -/
theorem unionEquations_subset_inf_of_normal (N₁ N₂ : Subgroup (GX G X))
    [N₁.Normal] [N₂.Normal] :
    unionEquations (N₁ : Set (GX G X)) (N₂ : Set (GX G X)) ⊆
      ((N₁ ⊓ N₂ : Subgroup (GX G X)) : Set (GX G X)) := by
  intro u hu
  obtain ⟨s, hs, t, ht, g, rfl⟩ := mem_unionEquations.mp hu
  exact Subgroup.commutator_le_inf N₁ N₂
    (Subgroup.commutator_mem_commutator hs (‹N₂.Normal›.conj_mem t ht (inl g)))

/-- Over a $G$-domain $(H, \iota)$, the solution locus of the intersection $N_1 \cap N_2$ of two
normal subgroups of $G[X]$ equals the union $V_\iota(N_1) \cup V_\iota(N_2)$. -/
theorem V_inf_eq_union_of_normal (hdom : IsGDomain ι) (N₁ N₂ : Subgroup (GX G X))
    [N₁.Normal] [N₂.Normal] :
    V ι ((N₁ ⊓ N₂ : Subgroup (GX G X)) : Set (GX G X)) =
      V ι (N₁ : Set (GX G X)) ∪ V ι (N₂ : Set (GX G X)) := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (V_antitone ι Set.inter_subset_left)
      (V_antitone ι Set.inter_subset_right))
  rw [← V_unionEquations hdom]
  exact V_antitone ι (unionEquations_subset_inf_of_normal N₁ N₂)

/-- Over a $G$-domain $(H, \iota)$, the solution locus of the intersection of two $H$-radical
ideals equals the union of their solution loci. -/
theorem IsRadicalIdeal.V_inf_eq_union (hdom : IsGDomain ι) {N₁ N₂ : Subgroup (GX G X)}
    (h₁ : IsRadicalIdeal ι N₁) (h₂ : IsRadicalIdeal ι N₂) :
    V ι ((N₁ ⊓ N₂ : Subgroup (GX G X)) : Set (GX G X)) =
      V ι (N₁ : Set (GX G X)) ∪ V ι (N₂ : Set (GX G X)) := by
  have := h₁.normal
  have := h₂.normal
  exact V_inf_eq_union_of_normal hdom N₁ N₂

/-- Over a $G$-domain $(H, \iota)$, the $H$-radical of the commutator system `unionEquations S T`
equals the intersection $\mathrm{Rad}_\iota(S) \cap \mathrm{Rad}_\iota(T)$. -/
theorem Rad_unionEquations (hdom : IsGDomain ι) (S T : Set (GX G X)) :
    Rad ι (unionEquations S T) = Rad ι S ⊓ Rad ι T := by
  rw [Rad_def, V_unionEquations hdom, I_union, ← Rad_def, ← Rad_def]

/-- When $\iota(g) \ne 1$ for some $g \in G$, any subgroup $N \le G[X]$ with a nonempty solution
locus $V_\iota(N)$ is proper ($N \ne \top$). -/
theorem ne_top_of_V_nonempty {N : Subgroup (GX G X)} (hcoeff : ∃ g : G, ι g ≠ 1)
    (hne : (V ι (N : Set (GX G X))).Nonempty) :
    N ≠ ⊤ := by
  rintro rfl
  obtain ⟨g, hg⟩ := hcoeff
  obtain ⟨v, hv⟩ := hne
  exact hg (by simpa using mem_V.1 hv (inl g) trivial)

/-- Every proper $H$-radical ideal $N \ne \top$ has a nonempty solution locus $V_\iota(N)$, without
any assumption on $\iota$. -/
theorem IsRadicalIdeal.V_nonempty_of_ne_top {N : Subgroup (GX G X)}
    (hN : IsRadicalIdeal ι N) (hne : N ≠ ⊤) :
    (V ι (N : Set (GX G X))).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  apply hne
  rw [← hN.Rad_eq, Rad_def, hemp, I_empty]

/-- Under a nontrivial coefficient image ($\exists g \in G,\; \iota(g) \ne 1$), an $H$-radical
ideal $N$ has nonempty solution locus $V_\iota(N)$ if and only if $N \ne \top$. -/
theorem IsRadicalIdeal.V_nonempty_iff_ne_top {N : Subgroup (GX G X)}
    (hN : IsRadicalIdeal ι N) (hcoeff : ∃ g : G, ι g ≠ 1) :
    (V ι (N : Set (GX G X))).Nonempty ↔ N ≠ ⊤ :=
  ⟨ne_top_of_V_nonempty hcoeff, hN.V_nonempty_of_ne_top⟩

/-- Bundled properness criterion on `RadicalIdeal ι X` when $\exists g \in G,\; \iota(g) \ne 1$. -/
theorem RadicalIdeal.V_nonempty_iff_ne_top (J : RadicalIdeal ι X)
    (hcoeff : ∃ g : G, ι g ≠ 1) :
    (V ι ((J : Subgroup (GX G X)) : Set (GX G X))).Nonempty ↔ J ≠ ⊤ := by
  rw [J.isRadicalIdeal.V_nonempty_iff_ne_top hcoeff]
  exact not_congr ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

end DomainIntersection

/-! ### Prime ($H$-irreducible) radical ideals and the four-way equivalence -/

section PrimeIdeal

variable {G H X : Type*} [Group G] [Group H]

/-- A subgroup $P \le G[X]$ is an *$H$-prime ideal* (or *$H$-irreducible radical ideal*) relative
to $\iota : G \to^* H$ if $P$ is a proper $H$-radical ideal ($P \ne \top$) and for all $H$-radical
ideals $N_1, N_2$, $N_1 \cap N_2 \le P$ implies $N_1 \le P$ or $N_2 \le P$. -/
def IsPrimeIdeal (ι : G →* H) (P : Subgroup (GX G X)) : Prop :=
  IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧
    ∀ ⦃N₁ N₂ : Subgroup (GX G X)⦄,
      IsRadicalIdeal ι N₁ → IsRadicalIdeal ι N₂ → N₁ ⊓ N₂ ≤ P → N₁ ≤ P ∨ N₂ ≤ P

/-- Definitional expansion of `IsPrimeIdeal`. -/
theorem isPrimeIdeal_def (ι : G →* H) (P : Subgroup (GX G X)) :
    IsPrimeIdeal ι P ↔
      IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧
        ∀ ⦃N₁ N₂ : Subgroup (GX G X)⦄,
          IsRadicalIdeal ι N₁ → IsRadicalIdeal ι N₂ → N₁ ⊓ N₂ ≤ P → N₁ ≤ P ∨ N₂ ≤ P :=
  Iff.rfl

variable {ι : G →* H}

/-- Every $H$-prime ideal is an $H$-radical ideal. -/
theorem IsPrimeIdeal.isRadicalIdeal {P : Subgroup (GX G X)} (hP : IsPrimeIdeal ι P) :
    IsRadicalIdeal ι P := hP.1

/-- Every $H$-prime ideal is a proper subgroup of $G[X]$. -/
theorem IsPrimeIdeal.ne_top {P : Subgroup (GX G X)} (hP : IsPrimeIdeal ι P) : P ≠ ⊤ := hP.2.1

/-- Every $H$-prime ideal is normal in $G[X]$. -/
theorem IsPrimeIdeal.normal {P : Subgroup (GX G X)} (hP : IsPrimeIdeal ι P) : P.Normal :=
  hP.isRadicalIdeal.normal

/-- Prime splitting property of an $H$-prime ideal on binary intersections of $H$-radical ideals. -/
theorem IsPrimeIdeal.le_or_le_of_inf_le {P N₁ N₂ : Subgroup (GX G X)}
    (hP : IsPrimeIdeal ι P) (h₁ : IsRadicalIdeal ι N₁) (h₂ : IsRadicalIdeal ι N₂)
    (hle : N₁ ⊓ N₂ ≤ P) :
    N₁ ≤ P ∨ N₂ ≤ P :=
  hP.2.2 h₁ h₂ hle

/-- The top subgroup $\top = G[X]$ is never an $H$-prime ideal. -/
@[simp] theorem not_isPrimeIdeal_top : ¬ IsPrimeIdeal ι (⊤ : Subgroup (GX G X)) :=
  fun h ↦ h.ne_top rfl

/-- Every $H$-prime ideal is meet-irreducible among $H$-radical ideals: if $N_1 \cap N_2 = P$, then
$N_1 = P$ or $N_2 = P$. -/
theorem IsPrimeIdeal.eq_or_eq_of_inf_eq {P N₁ N₂ : Subgroup (GX G X)}
    (hP : IsPrimeIdeal ι P) (h₁ : IsRadicalIdeal ι N₁) (h₂ : IsRadicalIdeal ι N₂)
    (heq : N₁ ⊓ N₂ = P) :
    N₁ = P ∨ N₂ = P :=
  (hP.le_or_le_of_inf_le h₁ h₂ heq.le).imp
    (fun hle ↦ hle.antisymm (heq ▸ inf_le_left))
    (fun hle ↦ hle.antisymm (heq ▸ inf_le_right))

/-- Over a $G$-domain $(H, \iota)$, a subgroup $P \le G[X]$ is an $H$-prime ideal if and only if
$P$ is a proper $H$-radical ideal that is meet-irreducible among $H$-radical ideals. -/
theorem isPrimeIdeal_iff_meet_irreducible (hdom : IsGDomain ι) {P : Subgroup (GX G X)} :
    IsPrimeIdeal ι P ↔
      IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧
        ∀ ⦃N₁ N₂ : Subgroup (GX G X)⦄,
          IsRadicalIdeal ι N₁ → IsRadicalIdeal ι N₂ → N₁ ⊓ N₂ = P → N₁ = P ∨ N₂ = P := by
  refine ⟨fun hP ↦ ⟨hP.isRadicalIdeal, hP.ne_top, fun _ _ h₁ h₂ heq ↦
      hP.eq_or_eq_of_inf_eq h₁ h₂ heq⟩, ?_⟩
  rintro ⟨hPrad, hPne, hm⟩
  refine ⟨hPrad, hPne, fun {N₁ N₂} h₁ h₂ hle ↦ ?_⟩
  let M₁ : Subgroup (GX G X) := Rad ι ((N₁ : Set (GX G X)) ∪ (P : Set (GX G X)))
  let M₂ : Subgroup (GX G X) := Rad ι ((N₂ : Set (GX G X)) ∪ (P : Set (GX G X)))
  have hM₁ : IsRadicalIdeal ι M₁ := isRadicalIdeal_Rad _
  have hM₂ : IsRadicalIdeal ι M₂ := isRadicalIdeal_Rad _
  have hV : V ι ((M₁ ⊓ M₂ : Subgroup (GX G X)) : Set (GX G X)) = V ι (P : Set (GX G X)) := by
    rw [hM₁.V_inf_eq_union hdom hM₂, V_Rad, V_Rad, V_union, V_union,
      ← Set.union_inter_distrib_right, ← h₁.V_inf_eq_union hdom h₂,
      Set.inter_eq_right.2 (V_antitone ι hle)]
  have hM_eq : M₁ ⊓ M₂ = P := ((hM₁.inf hM₂).eq_iff_V_eq hPrad).2 hV
  have hN₁M₁ : N₁ ≤ M₁ := Set.subset_union_left.trans (subset_Rad _)
  have hN₂M₂ : N₂ ≤ M₂ := Set.subset_union_left.trans (subset_Rad _)
  exact (hm hM₁ hM₂ hM_eq).imp (fun (e : M₁ = P) ↦ hN₁M₁.trans e.le)
    (fun (e : M₂ = P) ↦ hN₂M₂.trans e.le)

/-- An element `J : RadicalIdeal ι X` is inf-prime in the lattice `RadicalIdeal ι X` if and only if
its underlying subgroup satisfies `IsPrimeIdeal ι`. -/
theorem RadicalIdeal.infPrime_iff_isPrimeIdeal (J : RadicalIdeal ι X) :
    InfPrime J ↔ IsPrimeIdeal ι (J : Subgroup (GX G X)) := by
  rw [InfPrime, isMax_iff_eq_top, isPrimeIdeal_def]
  refine ⟨fun ⟨hne, hinf⟩ ↦ ⟨J.2, fun htop ↦ hne (Subtype.ext htop),
      fun {N₁ N₂} h₁ h₂ hle ↦ hinf (b := ⟨N₁, h₁⟩) (c := ⟨N₂, h₂⟩) hle⟩,
    fun ⟨_, hne, hinf⟩ ↦ ⟨fun htop ↦ hne (congrArg Subtype.val htop),
      fun {A B} hle ↦ hinf A.2 B.2 hle⟩⟩

/-- Over a $G$-domain $(H, \iota)$, an element `J : RadicalIdeal ι X` is meet-irreducible
(`InfIrred J`) in `RadicalIdeal ι X` if and only if its underlying subgroup satisfies
`IsPrimeIdeal ι`. -/
theorem RadicalIdeal.infIrred_iff_isPrimeIdeal (hdom : IsGDomain ι) (J : RadicalIdeal ι X) :
    InfIrred J ↔ IsPrimeIdeal ι (J : Subgroup (GX G X)) := by
  rw [InfIrred, isMax_iff_eq_top, isPrimeIdeal_iff_meet_irreducible hdom]
  refine ⟨fun ⟨hne, hinf⟩ ↦ ⟨J.2, fun htop ↦ hne (Subtype.ext htop),
      fun {N₁ N₂} h₁ h₂ heq ↦ ?_⟩,
    fun ⟨_, hne, hinf⟩ ↦ ⟨fun htop ↦ hne (congrArg Subtype.val htop),
      fun {A B} heq ↦ ?_⟩⟩
  · have hAB : (⟨N₁, h₁⟩ : RadicalIdeal ι X) ⊓ ⟨N₂, h₂⟩ = J := Subtype.ext heq
    exact (hinf hAB).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · exact (hinf A.2 B.2 (congrArg Subtype.val heq)).imp Subtype.ext Subtype.ext

/-- Without any domain or coefficient assumption, a normal subgroup $P \trianglelefteq G[X]$ is an
$H$-radical ideal with Zariski-irreducible locus $V_\iota(P)$ if and only if $(G[X]/P, \kappa_P)$
is discriminated by $(H, \iota)$. -/
theorem isRadicalIdeal_and_isIrreducible_V_iff_isDiscriminatedBy
    (P : Subgroup (GX G X)) [P.Normal] :
    (IsRadicalIdeal ι P ∧
      @IsIrreducible (X → H) (zariskiTopology ι X) (V ι (P : Set (GX G X)))) ↔
      IsDiscriminatedBy (GX.quotientCoeff P) ι := by
  constructor
  · rintro ⟨hP, hirr⟩
    have hdisc : IsDiscriminatedBy (CoordGroup.coeff ι (P : Set (GX G X))) ι :=
      isIrreducible_V_iff_isDiscriminatedBy.1 hirr
    rw [CoordGroup.coeff_def] at hdisc
    let e : GX G X ⧸ P ≃* GX G X ⧸ Rad ι (P : Set (GX G X)) :=
      QuotientGroup.quotientMulEquivOfEq hP.Rad_eq.symm
    let φ : GHom (GX.quotientCoeff P) (GX.quotientCoeff (Rad ι (P : Set (GX G X)))) :=
      { toMonoidHom := e.toMonoidHom
        map_coeff' := fun g ↦ by simp [e] }
    exact hdisc.of_injective φ e.injective
  · intro hdisc
    have hP : IsRadicalIdeal ι P := (isRadicalIdeal_iff_isSeparatedBy P).2 hdisc.isSeparatedBy
    refine ⟨hP, isIrreducible_V_iff_isDiscriminatedBy.2 ?_⟩
    rw [CoordGroup.coeff_def]
    let e : GX G X ⧸ Rad ι (P : Set (GX G X)) ≃* GX G X ⧸ P :=
      QuotientGroup.quotientMulEquivOfEq hP.Rad_eq
    let φ : GHom (GX.quotientCoeff (Rad ι (P : Set (GX G X)))) (GX.quotientCoeff P) :=
      { toMonoidHom := e.toMonoidHom
        map_coeff' := fun g ↦ by simp [e] }
    exact hdisc.of_injective φ e.injective

/-- Over a $G$-domain $(H, \iota)$ with nontrivial coefficient image, a subgroup $P \le G[X]$ is an
$H$-prime ideal if and only if $P$ is an $H$-radical ideal and $V_\iota(P)$ is Zariski irreducible
in $(H^X, \mathcal{T}_{\mathrm{Zar}}(\iota, X))$. -/
theorem isPrimeIdeal_iff_isRadicalIdeal_and_isIrreducible
    (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1) {P : Subgroup (GX G X)} :
    IsPrimeIdeal ι P ↔
      IsRadicalIdeal ι P ∧
        @IsIrreducible (X → H) (zariskiTopology ι X) (V ι (P : Set (GX G X))) := by
  let := zariskiTopology ι X
  constructor
  · intro hP
    refine ⟨hP.isRadicalIdeal, hP.isRadicalIdeal.V_nonempty_of_ne_top hP.ne_top, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ hZ₁ hZ₂ hsub
    obtain ⟨S₁, rfl⟩ := (isClosed_iff_V hdom hcoeff Z₁).1 hZ₁
    obtain ⟨S₂, rfl⟩ := (isClosed_iff_V hdom hcoeff Z₂).1 hZ₂
    have hle : Rad ι S₁ ⊓ Rad ι S₂ ≤ P := by
      calc
        Rad ι S₁ ⊓ Rad ι S₂ = I ι (V ι S₁) ⊓ I ι (V ι S₂) := by rw [Rad_def, Rad_def]
        _ = I ι (V ι S₁ ∪ V ι S₂) := (I_union _ _).symm
        _ ≤ I ι (V ι (P : Set (GX G X))) := I_antitone ι hsub
        _ = P := by rw [← Rad_def, hP.isRadicalIdeal.Rad_eq]
    rcases hP.le_or_le_of_inf_le (isRadicalIdeal_Rad S₁) (isRadicalIdeal_Rad S₂) hle with h₁ | h₂
    · exact Or.inl (by simpa only [V_Rad] using V_antitone ι h₁)
    · exact Or.inr (by simpa only [V_Rad] using V_antitone ι h₂)
  · rintro ⟨hPrad, hirr⟩
    refine ⟨hPrad, ne_top_of_V_nonempty hcoeff hirr.nonempty, fun {N₁ N₂} h₁ h₂ hle ↦ ?_⟩
    have hsub : V ι (P : Set (GX G X)) ⊆
        V ι (N₁ : Set (GX G X)) ∪ V ι (N₂ : Set (GX G X)) := by
      rw [← h₁.V_inf_eq_union hdom h₂]
      exact V_antitone ι hle
    have hpre := isPreirreducible_iff_isClosed_union_isClosed.1 hirr.isPreirreducible
      _ _ (isClosed_V _) (isClosed_V _) hsub
    exact hpre.imp hPrad.le_iff_V_subset_V.2 hPrad.le_iff_V_subset_V.2

/-- Over a $G$-domain $(H, \iota)$ with nontrivial coefficient image, a normal subgroup
$P \trianglelefteq G[X]$ is an $H$-prime ideal if and only if $(G[X]/P, \kappa_P)$ is discriminated
by $(H, \iota)$. -/
theorem isPrimeIdeal_iff_isDiscriminatedBy
    (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1) (P : Subgroup (GX G X)) [P.Normal] :
    IsPrimeIdeal ι P ↔ IsDiscriminatedBy (GX.quotientCoeff P) ι :=
  (isPrimeIdeal_iff_isRadicalIdeal_and_isIrreducible hdom hcoeff).trans
    (isRadicalIdeal_and_isIrreducible_V_iff_isDiscriminatedBy P)

/-- Over a $G$-domain $(H, \iota)$ with nontrivial coefficient image, a quotient
$(G[X]/P, \kappa_P)$ by a normal subgroup $P \trianglelefteq G[X]$ is discriminated by $(H, \iota)$
if and only if $P$ is a proper $H$-radical ideal and $(G[X]/P, \kappa_P)$ is a $G$-domain. -/
theorem isDiscriminatedBy_quotientCoeff_iff
    (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1) (P : Subgroup (GX G X)) [P.Normal] :
    IsDiscriminatedBy (GX.quotientCoeff P) ι ↔
      IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧ IsGDomain (GX.quotientCoeff P) := by
  constructor
  · intro hdisc
    have hP : IsRadicalIdeal ι P := (isRadicalIdeal_iff_isSeparatedBy P).2 hdisc.isSeparatedBy
    obtain ⟨φ, -⟩ := (isDiscriminatedBy_def _ _).1 hdisc ∅ (by simp)
    have hne : (V ι (P : Set (GX G X))).Nonempty :=
      ⟨(GX.quotientHomEquiv ι P φ).1, (GX.quotientHomEquiv ι P φ).2⟩
    exact ⟨hP, ne_top_of_V_nonempty hcoeff hne, hdisc.isGDomain hdom⟩
  · rintro ⟨hP, hne, hdomP⟩
    obtain ⟨v, hv⟩ := hP.V_nonempty_of_ne_top hne
    exact ((isRadicalIdeal_iff_isSeparatedBy P).1 hP).isDiscriminatedBy hdomP
      ⟨GX.quotientEvalGHom v hv⟩

/-- Over a $G$-domain $(H, \iota)$ with nontrivial coefficient image, a normal subgroup
$P \trianglelefteq G[X]$ is an $H$-prime ideal if and only if $P$ is a proper $H$-radical ideal and
$(G[X]/P, \kappa_P)$ is a $G$-domain. -/
theorem isPrimeIdeal_iff_isGDomain_quotientCoeff
    (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1) (P : Subgroup (GX G X)) [P.Normal] :
    IsPrimeIdeal ι P ↔ IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧ IsGDomain (GX.quotientCoeff P) :=
  (isPrimeIdeal_iff_isDiscriminatedBy hdom hcoeff P).trans
    (isDiscriminatedBy_quotientCoeff_iff hdom hcoeff P)

/-- Four-way equivalence for a normal subgroup $P \trianglelefteq G[X]$ over a $G$-domain
$(H, \iota)$ with nontrivial coefficient image:
(1) `IsPrimeIdeal ι P`;
(2) `IsRadicalIdeal ι P` and Zariski irreducibility of `V ι P`;
(3) `IsDiscriminatedBy (GX.quotientCoeff P) ι`;
(4) `IsRadicalIdeal ι P`, `P ≠ ⊤`, and `IsGDomain (GX.quotientCoeff P)`. -/
theorem isPrimeIdeal_tfae
    (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1) (P : Subgroup (GX G X)) [P.Normal] :
    List.TFAE
      [IsPrimeIdeal ι P,
        IsRadicalIdeal ι P ∧
          @IsIrreducible (X → H) (zariskiTopology ι X) (V ι (P : Set (GX G X))),
        IsDiscriminatedBy (GX.quotientCoeff P) ι,
        IsRadicalIdeal ι P ∧ P ≠ ⊤ ∧ IsGDomain (GX.quotientCoeff P)] := by
  refine List.tfae_of_forall (b := IsPrimeIdeal ι P) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isPrimeIdeal_iff_isRadicalIdeal_and_isIrreducible hdom hcoeff).symm
  · exact (isPrimeIdeal_iff_isDiscriminatedBy hdom hcoeff P).symm
  · exact (isPrimeIdeal_iff_isGDomain_quotientCoeff hdom hcoeff P).symm

end PrimeIdeal

/-! ### Ascending chain condition and irredundant radical decomposition -/

section ChainConditionAndDecomposition

variable {G H : Type*} [Group G] [Group H] {ι : G →* H}

/-- Over an equationally Noetherian group $(H, \iota)$, the poset `RadicalIdeal ι X` of $H$-radical
ideals satisfies the ascending chain condition (`WellFoundedGT`) for every finite variable type
`X`. -/
theorem IsEquationallyNoetherian.wellFoundedGT_radicalIdeal
    (h : IsEquationallyNoetherian ι) (X : Type*) [Finite X] :
    WellFoundedGT (RadicalIdeal ι X) := by
  let := zariskiTopology ι X
  have := h.noetherianSpace (X := X)
  let e : (RadicalIdeal ι X)ᵒᵈ ↪o TopologicalSpace.Closeds (X → H) :=
    (locusOrderIsoRadicalIdealDual ι X).symm.toOrderEmbedding.trans
      { toFun := fun A ↦ ⟨A.1, A.2 ▸ isClosed_V _⟩
        inj' := fun A₁ A₂ hEq ↦ Subtype.ext (congrArg SetLike.coe hEq)
        map_rel_iff' := Iff.rfl }
  have hwf : WellFoundedLT (RadicalIdeal ι X)ᵒᵈ := e.wellFoundedLT
  exact (wellFoundedLT_dual_iff (RadicalIdeal ι X)).mp hwf

/-- Whenever `RadicalIdeal ι X` satisfies the ascending chain condition (`WellFoundedGT`), every
system of equations $S \subseteq G[X]$ admits a finite subsystem $S_0 \subseteq S$ with the same
solution locus $V_\iota(S_0) = V_\iota(S)$. -/
theorem exists_finite_V_eq_of_wellFoundedGT_radicalIdeal {X : Type*}
    (S : Set (GX G X)) [WellFoundedGT (RadicalIdeal ι X)] :
    ∃ S₀ ⊆ S, S₀.Finite ∧ V ι S₀ = V ι S := by
  let ℱ : Set (RadicalIdeal ι X) :=
    RadicalIdeal.ofSet ι '' {F : Set (GX G X) | F ⊆ S ∧ F.Finite}
  have hne : ℱ.Nonempty :=
    ⟨RadicalIdeal.ofSet ι ∅, ∅, ⟨Set.empty_subset S, Set.finite_empty⟩, rfl⟩
  obtain ⟨M, ⟨S₀, ⟨hS₀, hfin⟩, rfl⟩, hmax⟩ := wellFounded_gt.has_min ℱ hne
  refine ⟨S₀, hS₀, hfin, (V_antitone ι hS₀).antisymm' ?_⟩
  have hsub : S ⊆ Rad ι S₀ := by
    intro s hs
    have hins : RadicalIdeal.ofSet ι (insert s S₀) ∈ ℱ :=
      ⟨insert s S₀, ⟨Set.insert_subset hs hS₀, hfin.insert s⟩, rfl⟩
    have hle : RadicalIdeal.ofSet ι S₀ ≤ RadicalIdeal.ofSet ι (insert s S₀) :=
      Rad_monotone ι (Set.subset_insert s S₀)
    have hEq : RadicalIdeal.ofSet ι S₀ = RadicalIdeal.ofSet ι (insert s S₀) :=
      hle.lt_or_eq.resolve_left (hmax _ hins)
    have hRadEq : Rad ι (insert s S₀) = Rad ι S₀ := congrArg Subtype.val hEq.symm
    have hs_mem : s ∈ Rad ι (insert s S₀) := subset_Rad _ (Set.mem_insert s S₀)
    rwa [hRadEq] at hs_mem
  rw [← V_Rad]
  exact V_antitone ι hsub

/-- Universe-polymorphic ascending chain characterization of equational Noetherianity: $(H, \iota)$
is equationally Noetherian if and only if `RadicalIdeal ι X` satisfies `WellFoundedGT` for every
finite variable type `X`. -/
theorem isEquationallyNoetherian_iff_forall_finite_wellFoundedGT :
    IsEquationallyNoetherian ι ↔
      ∀ (X : Type*) [Finite X], WellFoundedGT (RadicalIdeal ι X) :=
  ⟨fun h X _ ↦ IsEquationallyNoetherian.wellFoundedGT_radicalIdeal h X,
    fun h ↦ isEquationallyNoetherian_iff.2 fun X _ S ↦
      have := h X
      exists_finite_V_eq_of_wellFoundedGT_radicalIdeal (ι := ι) S⟩

/-- Unconditional ascending chain characterization of equational Noetherianity on `Fin n`:
$(H, \iota)$ is equationally Noetherian if and only if `RadicalIdeal ι (Fin n)` satisfies
`WellFoundedGT` for every $n \in \mathbb{N}$. -/
theorem isEquationallyNoetherian_iff_wellFoundedGT_radicalIdeal :
    IsEquationallyNoetherian ι ↔ ∀ n : ℕ, WellFoundedGT (RadicalIdeal ι (Fin n)) := by
  refine ⟨fun h n ↦ IsEquationallyNoetherian.wellFoundedGT_radicalIdeal h (Fin n),
    fun h ↦ isEquationallyNoetherian_iff.2 fun (X : Type) _ S ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  have := h n
  exact exists_finite_V_eq_of_map
    (Monoid.Coprod.map (.id G) (FreeGroup.map e)) (· ∘ e.symm)
    (fun v s ↦ by simp [Function.comp_assoc])
    (exists_finite_V_eq_of_wellFoundedGT_radicalIdeal (ι := ι)
      (Monoid.Coprod.map (.id G) (FreeGroup.map e) '' S))

/-- **Irredundant discriminated radical decomposition**: over an equationally Noetherian group
$(H, \iota)$ in finitely many variables `X`, the radical $\mathrm{Rad}_\iota(S)$ of any system
$S \subseteq G[X]$ decomposes as a finite intersection $\bigcap_{i=1}^m P_i$ of pairwise
incomparable $H$-radical ideals whose quotients $(G[X]/P_i, \kappa_{P_i})$ are discriminated by
$(H, \iota)$. -/
theorem IsEquationallyNoetherian.exists_discriminated_iInf_eq_Rad {X : Type*}
    (h : IsEquationallyNoetherian ι) [Finite X] (S : Set (GX G X)) :
    ∃ (m : ℕ) (P : Fin m → RadicalIdeal ι X),
      (∀ i, IsDiscriminatedBy (GX.quotientCoeff (P i : Subgroup (GX G X))) ι) ∧
      (∀ i j, P i ≤ P j → i = j) ∧
      Rad ι S = ⨅ i : Fin m, (P i : Subgroup (GX G X)) := by
  obtain ⟨m, T, -, hirr, hincomp, hU, -⟩ := h.exists_injective_coordGroup_toPi S
  let P : Fin m → RadicalIdeal ι X := fun i ↦ RadicalIdeal.ofSet ι (T i)
  refine ⟨m, P, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hdisc := isIrreducible_V_iff_isDiscriminatedBy.1 (hirr i)
    rwa [CoordGroup.coeff_def] at hdisc
  · have hV : V ι (T j) ⊆ V ι (T i) := by
      simpa only [P, RadicalIdeal.coe_ofSet, V_Rad] using V_antitone ι hij
    exact (hincomp j i hV).symm
  · rw [Rad_def, hU, I_iUnion]
    exact iInf_congr fun i ↦ (Rad_def (T i)).symm

/-- **Irredundant prime radical decomposition over $G$-domains**: over an equationally Noetherian
$G$-domain $(H, \iota)$ with nontrivial coefficient image and finite variable type `X`, the radical
$\mathrm{Rad}_\iota(S)$ of any system $S \subseteq G[X]$ decomposes as a finite intersection
$\bigcap_{i=1}^m P_i$ of pairwise incomparable $H$-prime ideals whose quotients are discriminated
by $(H, \iota)$. -/
theorem IsEquationallyNoetherian.exists_primeIdeal_iInf_eq_Rad {X : Type*}
    (h : IsEquationallyNoetherian ι) (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1)
    [Finite X] (S : Set (GX G X)) :
    ∃ (m : ℕ) (P : Fin m → Subgroup (GX G X)),
      (∀ i, IsPrimeIdeal ι (P i)) ∧
      (∀ i j, P i ≤ P j → i = j) ∧
      Rad ι S = ⨅ i : Fin m, P i := by
  obtain ⟨m, P, hdisc, hincomp, hRad⟩ :=
    IsEquationallyNoetherian.exists_discriminated_iInf_eq_Rad h S
  exact ⟨m, fun i ↦ (P i : Subgroup (GX G X)),
    fun i ↦ (isPrimeIdeal_iff_isDiscriminatedBy hdom hcoeff (P i : Subgroup (GX G X))).2 (hdisc i),
    fun i j hij ↦ hincomp i j hij, hRad⟩

end ChainConditionAndDecomposition

/-! ### Non-vacuity witnesses over the rank-two free group -/

section Witnesses

open FreeGroup

/-- Over the nonabelian free group $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ with identity
coefficients and one variable $x$, the normal closure $\mathrm{ncl}(\{x^2\})$ is normal in
$F_2[\{*\}]$ yet is not an $F_2$-radical ideal. -/
theorem not_isRadicalIdeal_normalClosure_sq_freeGroupTwo :
    ¬ IsRadicalIdeal (.id (FreeGroup (Fin 2)))
      (normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ^ 2}) := by
  intro h
  have hEq : Rad (.id (FreeGroup (Fin 2)))
      {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ^ 2} =
      normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ^ 2} := by
    rw [← Rad_normalClosure]
    exact h.Rad_eq
  exact rad_sq.2 (hEq.symm.trans rad_sq.1)

/-- Over $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ with identity coefficients and one variable
$x$, the normal closure $\mathrm{ncl}(\{x\}) = \mathrm{Rad}_{F_2}(\{x^2\})$ is an $F_2$-prime
ideal. -/
theorem isPrimeIdeal_normalClosure_var_freeGroupTwo :
    IsPrimeIdeal (.id (FreeGroup (Fin 2)))
      (normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit)}) := by
  have hdom : IsGDomain (.id (FreeGroup (Fin 2))) := FreeGroup.isGDomain_id
  have hcoeff : ∃ g : FreeGroup (Fin 2), MonoidHom.id (FreeGroup (Fin 2)) g ≠ 1 :=
    ⟨of 0, by decide⟩
  have hPrad : IsRadicalIdeal (.id (FreeGroup (Fin 2)))
      (normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit)}) := by
    rw [← rad_sq.1]
    exact isRadicalIdeal_Rad _
  have hVP : V (.id (FreeGroup (Fin 2)))
      ((normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit)} :
        Subgroup (GX (FreeGroup (Fin 2)) Unit)) : Set (GX (FreeGroup (Fin 2)) Unit)) =
      {fun _ ↦ (1 : FreeGroup (Fin 2))} := by
    rw [V_normalClosure]
    ext v
    simp [funext_iff, Unique.forall_iff]
  refine (isPrimeIdeal_iff_isRadicalIdeal_and_isIrreducible hdom hcoeff).2 ⟨hPrad, ?_⟩
  let := zariskiTopology (.id (FreeGroup (Fin 2))) Unit
  rw [hVP]
  exact isIrreducible_singleton

/-- Over $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ with generators $a = \mathrm{of}\,0$ and
$b = \mathrm{of}\,1$, the vanishing ideal $Q = I_{F_2}(\{a, b\})$ in one variable is a proper
$F_2$-radical ideal ($Q \ne \top$) that is not $F_2$-prime, decomposing strictly as
$I_{F_2}(\{a\}) \cap I_{F_2}(\{b\})$. -/
theorem isRadicalIdeal_and_not_isPrimeIdeal_pair_freeGroupTwo :
    let F₂ := FreeGroup (Fin 2)
    let va : Unit → F₂ := fun _ ↦ of 0
    let vb : Unit → F₂ := fun _ ↦ of 1
    let Q : Subgroup (GX F₂ Unit) := I (.id F₂) {va, vb}
    IsRadicalIdeal (.id F₂) Q ∧ Q ≠ ⊤ ∧ ¬ IsPrimeIdeal (.id F₂) Q ∧
      Q = I (.id F₂) {va} ⊓ I (.id F₂) {vb} ∧
      ¬ (I (.id F₂) {va} ≤ Q) ∧ ¬ (I (.id F₂) {vb} ≤ Q) := by
  intro F₂ va vb Q
  have hQrad : IsRadicalIdeal (.id F₂) Q := isRadicalIdeal_I _
  have hcoeff : ∃ g : F₂, MonoidHom.id F₂ g ≠ 1 := ⟨of 0, by decide⟩
  have hvaV : va ∈ V (.id F₂) (Q : Set (GX F₂ Unit)) := subset_V_I _ (Or.inl rfl)
  have hQne : Q ≠ ⊤ := ne_top_of_V_nonempty hcoeff ⟨va, hvaV⟩
  have hQdecomp : Q = I (.id F₂) {va} ⊓ I (.id F₂) {vb} := by
    change I (.id F₂) ({va} ∪ {vb}) = _
    exact I_union _ _
  have hab : (of 0 : F₂) ≠ of 1 := by decide
  have hnot_a : ¬ (I (.id F₂) {va} ≤ Q) := by
    intro hle
    let wa : GX F₂ Unit := inr (of ()) * (inl (of 0 : F₂))⁻¹
    have hwa_mem : wa ∈ I (.id F₂) {va} := by simp [wa, va]
    have hwa_Q := mem_I.1 (hle hwa_mem) vb (Or.inr rfl)
    exact hab.symm (mul_inv_eq_one.1 (by simpa [wa, vb] using hwa_Q))
  have hnot_b : ¬ (I (.id F₂) {vb} ≤ Q) := by
    intro hle
    let wb : GX F₂ Unit := inr (of ()) * (inl (of 1 : F₂))⁻¹
    have hwb_mem : wb ∈ I (.id F₂) {vb} := by simp [wb, vb]
    have hwb_Q := mem_I.1 (hle hwb_mem) va (Or.inl rfl)
    exact hab (mul_inv_eq_one.1 (by simpa [wb, va] using hwb_Q))
  have hQnot_prime : ¬ IsPrimeIdeal (.id F₂) Q := fun hprime ↦
    (hprime.le_or_le_of_inf_le (isRadicalIdeal_I _) (isRadicalIdeal_I _) hQdecomp.ge).elim
      hnot_a hnot_b
  exact ⟨hQrad, hQne, hQnot_prime, hQdecomp, hnot_a, hnot_b⟩

/-- The complete lattice `RadicalIdeal (.id (FreeGroup (Fin 2))) Unit` is nontrivial. -/
instance instNontrivialRadicalIdealFreeGroupTwoUnit :
    Nontrivial (RadicalIdeal (.id (FreeGroup (Fin 2))) Unit) := by
  refine ⟨⟨normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit)},
      isPrimeIdeal_normalClosure_var_freeGroupTwo.isRadicalIdeal⟩, ⊤, ?_⟩
  intro hEq
  exact isPrimeIdeal_normalClosure_var_freeGroupTwo.ne_top (congrArg Subtype.val hEq)

/-- Non-vacuity witness: there exists an $F_2$-prime ideal on the nontrivial carrier
`GX (FreeGroup (Fin 2)) Unit`. -/
theorem exists_nontrivial_isPrimeIdeal_freeGroupTwo :
    ∃ P : Subgroup (GX (FreeGroup (Fin 2)) Unit),
      IsPrimeIdeal (.id (FreeGroup (Fin 2))) P :=
  ⟨_, isPrimeIdeal_normalClosure_var_freeGroupTwo⟩

/-- Non-tautology witness: there exists a normal subgroup of `GX (FreeGroup (Fin 2)) Unit` that is
not an $F_2$-radical ideal. -/
theorem exists_nontrivial_normal_not_isRadicalIdeal_freeGroupTwo :
    ∃ N : Subgroup (GX (FreeGroup (Fin 2)) Unit),
      N.Normal ∧ ¬ IsRadicalIdeal (.id (FreeGroup (Fin 2))) N :=
  ⟨_, inferInstance, not_isRadicalIdeal_normalClosure_sq_freeGroupTwo⟩

/-- Non-tautology witness: there exists a proper $F_2$-radical ideal on
`GX (FreeGroup (Fin 2)) Unit` that is not an $F_2$-prime ideal. -/
theorem exists_nontrivial_isRadicalIdeal_ne_top_not_isPrimeIdeal_freeGroupTwo :
    ∃ Q : Subgroup (GX (FreeGroup (Fin 2)) Unit),
      IsRadicalIdeal (.id (FreeGroup (Fin 2))) Q ∧
        Q ≠ ⊤ ∧ ¬ IsPrimeIdeal (.id (FreeGroup (Fin 2))) Q := by
  obtain ⟨h₁, h₂, h₃, -⟩ := isRadicalIdeal_and_not_isPrimeIdeal_pair_freeGroupTwo
  exact ⟨_, h₁, h₂, h₃⟩

end Witnesses

end PaperLib.GroupAlgGeom
