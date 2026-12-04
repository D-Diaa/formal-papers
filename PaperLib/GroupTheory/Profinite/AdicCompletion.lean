module

public import PaperLib.GroupTheory.Profinite.AdicFiltration
public import TauCeti.GroupTheory.QuotientGroup.Map

import TauCeti.Algebra.Group.Subgroup.FiniteFiltration

/-!
# Projective Quotient Towers and Filtration-Adic Group Completions

This module develops filtration-adic completions of groups along antitone sequences of normal
subgroups as compatible-family subgroups of projective quotient towers over `GrpCat`, establishing
exactness, separated principal kernel filtrations, truncation isomorphisms, eventually-constant
completeness, functoriality along arbitrary cutoff functions `ρ : ℕ → ℕ` with witness independence,
cofinal invariance, and canonical pronilpotent, lower `p`-central, and dyadic `ℤ` realizations.

## Main declarations

- `PaperLib.Subgroup.adicTower`, `PaperLib.Subgroup.AdicCompletion`,
  `PaperLib.Subgroup.AdicCompletion.proj`, `PaperLib.Subgroup.AdicCompletion.lift`,
  `PaperLib.Subgroup.toAdicCompletion`: projective quotient tower and filtration-adic completion
  of a group along an antitone normal filtration.
- `PaperLib.Subgroup.ker_toAdicCompletion`, `PaperLib.Subgroup.toAdicCompletion_injective_iff`,
  `PaperLib.Subgroup.AdicCompletion.proj_surjective`,
  `PaperLib.Subgroup.AdicCompletion.kerFiltration`,
  `PaperLib.Subgroup.AdicCompletion.isSeparatedFiltration_kerFiltration`,
  `PaperLib.Subgroup.AdicCompletion.isPrincipalFiltration_kerFiltration`,
  `PaperLib.Subgroup.AdicCompletion.quotientKerFiltrationEquiv`: exactness, projection surjectivity,
  separated principal kernel filtration, and truncation isomorphisms.
- `PaperLib.Subgroup.adicCompletionEquivOfEventuallyBot`,
  `PaperLib.Subgroup.adicCompletionEquivOfFinite`,
  `PaperLib.Subgroup.adicCompletionEquivQuotientOfEventuallyEq`,
  `PaperLib.Subgroup.adicCompletionEquivQuotientOfConst`: completeness under eventual vanishing,
  separated filtrations on finite groups, and eventually-constant or constant filtrations.
- `PaperLib.Subgroup.AdicCompletion.mapOfReindex`,
  `PaperLib.Subgroup.AdicCompletion.proj_mapOfReindex_of_le`,
  `PaperLib.Subgroup.AdicCompletion.mapOfReindex_unique`,
  `PaperLib.Subgroup.AdicCompletion.mapOfReindex_eq_mapOfReindex`,
  `PaperLib.Subgroup.AdicCompletion.map`, `PaperLib.Subgroup.AdicCompletion.congrOfCofinal`:
  reindexed functoriality along arbitrary cutoff maps, witness independence, and cofinal filtration
  invariance.
- `PaperLib.Subgroup.LowerCentralAdicCompletion`,
  `PaperLib.Subgroup.lowerCentralAdicCompletionEquiv`,
  `PaperLib.Subgroup.PLowerCentralAdicCompletion`,
  `PaperLib.Subgroup.lowerCentralToPLowerCentralAdicCompletion`,
  `PaperLib.Subgroup.pLowerCentralAdicCompletionEquiv`,
  `PaperLib.Subgroup.toAdicCompletion_dyadicZFiltration_injective`,
  `PaperLib.Subgroup.not_surjective_toAdicCompletion_dyadicZFiltration`: canonical realizations,
  comparison homomorphism, and separation witnesses.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Addison-Wesley, 1966.
- J. D. Dixon, M. P. F. du Sautoy, A. Mann, D. Segal, *Analytic Pro-$p$ Groups*, Cambridge
  University Press, 1999.
- M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie*, Ann. Sci. Éc. Norm. Supér. **71**
  (1954), 101–190.
- L. Ribes, P. Zalesskii, *Profinite Groups*, Springer-Verlag, Berlin, 2010.
-/

public section

open CategoryTheory Opposite

universe u v w

namespace PaperLib.Subgroup

open _root_.Subgroup

section TowerAndCompletion

variable {G : Type u} [Group G]

/-- The projective tower of quotient groups `k ↦ G ⧸ F k` attached to an antitone sequence `F` of
normal subgroups of `G`, with transition homomorphisms given by canonical quotient reduction. -/
@[expose]
def adicTower (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] :
    ℕᵒᵖ ⥤ GrpCat.{u} where
  obj k := GrpCat.of (G ⧸ F k.unop)
  map f := GrpCat.ofHom (TauCeti.QuotientGroup.mapOfLE (hanti (leOfHom f.unop)))
  map_id _ := GrpCat.hom_ext TauCeti.QuotientGroup.mapOfLE_refl
  map_comp f g := GrpCat.hom_ext
    (TauCeti.QuotientGroup.mapOfLE_comp (hanti (leOfHom f.unop)) (hanti (leOfHom g.unop))).symm

/-- Evaluating `adicTower F hanti` on an object `k : ℕᵒᵖ` yields `G ⧸ F k.unop`. -/
@[simp]
theorem adicTower_obj (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] (k : ℕᵒᵖ) :
    (adicTower F hanti).obj k = GrpCat.of (G ⧸ F k.unop) := rfl

/-- Evaluating `adicTower F hanti` on a morphism `f` yields the canonical quotient
reduction homomorphism `TauCeti.QuotientGroup.mapOfLE`. -/
@[simp]
theorem adicTower_map (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal]
    {j i : ℕᵒᵖ} (f : j ⟶ i) :
    (adicTower F hanti).map f =
      GrpCat.ofHom (TauCeti.QuotientGroup.mapOfLE (hanti (leOfHom f.unop))) := rfl

/-- Evaluating a transition map of `adicTower` on a coset representative yields the
canonical coset reduction. -/
theorem adicTower_map_mk (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal]
    {j i : ℕᵒᵖ} (f : j ⟶ i) (g : G) :
    (adicTower F hanti).map f (g : G ⧸ F j.unop) = (g : G ⧸ F i.unop) :=
  TauCeti.QuotientGroup.mapOfLE_mk (hanti (leOfHom f.unop)) g

/-- Every transition map in `adicTower` is surjective. -/
theorem adicTower_map_surjective (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal]
    {j i : ℕᵒᵖ} (f : j ⟶ i) :
    Function.Surjective ((adicTower F hanti).map f) :=
  TauCeti.QuotientGroup.mapOfLE_surjective (hanti (leOfHom f.unop))

/-- The filtration-adic completion `lim_← G ⧸ F k` of a group `G` along an antitone sequence `F`
of normal subgroups, realized as the compatible-family subgroup of the quotient tower
`adicTower F hanti`. -/
@[expose]
def AdicCompletion (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] : Type u :=
  TauCeti.completedGroup (adicTower F hanti)

/-- Group structure on `AdicCompletion` inherited from compatible families of quotients. -/
instance instGroupAdicCompletion (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] :
    Group (AdicCompletion F hanti) :=
  _root_.Subgroup.toGroup (TauCeti.completedGroup (adicTower F hanti))

end TowerAndCompletion

namespace AdicCompletion

section ProjectionsAndLift

variable {G : Type u} [Group G] {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]

/-- The level-`k` canonical projection homomorphism `AdicCompletion F hanti →* G ⧸ F k`. -/
@[expose]
def proj (k : ℕ) : AdicCompletion F hanti →* G ⧸ F k :=
  TauCeti.CompletedGroup.projection (F := adicTower F hanti) k

/-- Explicit equational unfolding of `AdicCompletion.proj`. -/
theorem proj_def (k : ℕ) :
    proj (F := F) (hanti := hanti) k =
      TauCeti.CompletedGroup.projection (F := adicTower F hanti) k := rfl

/-- Elements of `AdicCompletion` are uniquely determined by their finite-level quotient
projections. -/
@[ext]
theorem ext {x y : AdicCompletion F hanti} (h : ∀ k, proj k x = proj k y) : x = y :=
  TauCeti.CompletedGroup.ext h

/-- Compatibility of `AdicCompletion.proj` with transition maps: reducing `proj l x` from level `l`
to `k ≤ l` recovers `proj k x`. -/
@[simp]
theorem mapOfLE_proj {k l : ℕ} (hkl : k ≤ l) (x : AdicCompletion F hanti) :
    TauCeti.QuotientGroup.mapOfLE (hanti hkl) (proj l x) = proj k x :=
  TauCeti.CompletedGroup.map_projection (F := adicTower F hanti) k l hkl x

/-- Universal cone lift from a monoid `H` into `AdicCompletion F hanti` built from a compatible
family of homomorphisms `f k : H →* G ⧸ F k`. -/
@[expose]
def lift {H : Type v} [Monoid H] (f : ∀ k : ℕ, H →* G ⧸ F k)
    (hf : ∀ ⦃k l : ℕ⦄ (hkl : k ≤ l),
      (TauCeti.QuotientGroup.mapOfLE (hanti hkl)).comp (f l) = f k) :
    H →* AdicCompletion F hanti :=
  TauCeti.CompletedGroup.lift (F := adicTower F hanti) f (fun _ _ hkl ↦ hf hkl)

/-- Projecting `AdicCompletion.lift f hf x` to level `k` evaluates `f k x`. -/
@[simp]
theorem proj_lift {H : Type v} [Monoid H] (f : ∀ k : ℕ, H →* G ⧸ F k)
    (hf : ∀ ⦃k l : ℕ⦄ (hkl : k ≤ l),
      (TauCeti.QuotientGroup.mapOfLE (hanti hkl)).comp (f l) = f k)
    (k : ℕ) (x : H) :
    proj k (lift f hf x) = f k x :=
  TauCeti.CompletedGroup.projection_lift (F := adicTower F hanti) f (fun _ _ hkl ↦ hf hkl) k x

/-- Uniqueness of a homomorphism into `AdicCompletion F hanti` with prescribed projections. -/
theorem lift_unique {H : Type v} [Monoid H] (f : ∀ k : ℕ, H →* G ⧸ F k)
    (hf : ∀ ⦃k l : ℕ⦄ (hkl : k ≤ l),
      (TauCeti.QuotientGroup.mapOfLE (hanti hkl)).comp (f l) = f k)
    (g : H →* AdicCompletion F hanti) (hg : ∀ k, (proj k).comp g = f k) :
    g = lift f hf :=
  TauCeti.CompletedGroup.lift_unique (F := adicTower F hanti) f (fun _ _ hkl ↦ hf hkl) g hg

end ProjectionsAndLift

end AdicCompletion

section CommCompletion

/-- Commutative group structure on `AdicCompletion` when the ambient group is commutative. -/
instance instCommGroupAdicCompletion {A : Type u} [CommGroup A]
    (F : ℕ → Subgroup A) (hanti : Antitone F) :
    CommGroup (AdicCompletion F hanti) where
  mul_comm x y := by ext k; simp only [map_mul, mul_comm]

end CommCompletion

section ExactnessAndCompleteness

variable {G : Type u} [Group G]

/-- The canonical completion homomorphism `G →* AdicCompletion F hanti` sending each element `g`
to its compatible family of cosets `(g mod F k)_{k ∈ ℕ}`. -/
@[expose]
def toAdicCompletion (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] :
    G →* AdicCompletion F hanti :=
  AdicCompletion.lift (fun k ↦ QuotientGroup.mk' (F k))
    (fun _ _ hkl ↦ TauCeti.QuotientGroup.mapOfLE_comp_mk' (hanti hkl))

/-- Explicit equational unfolding of `toAdicCompletion`. -/
theorem toAdicCompletion_def (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] :
    toAdicCompletion F hanti =
      AdicCompletion.lift (fun k ↦ QuotientGroup.mk' (F k))
        (fun _ _ hkl ↦ TauCeti.QuotientGroup.mapOfLE_comp_mk' (hanti hkl)) := rfl

/-- Projecting `toAdicCompletion F hanti g` to level `k` yields the coset of `g` in `G ⧸ F k`. -/
@[simp, grind =]
theorem AdicCompletion.proj_toAdicCompletion {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (k : ℕ) (g : G) :
    AdicCompletion.proj k (toAdicCompletion F hanti g) = (g : G ⧸ F k) :=
  AdicCompletion.proj_lift _ _ k g

/-- The kernel of `toAdicCompletion F hanti` equals the intersection `⨅ k, F k`. -/
@[simp]
theorem ker_toAdicCompletion (F : ℕ → Subgroup G) (hanti : Antitone F) [∀ n, (F n).Normal] :
    (toAdicCompletion F hanti).ker = ⨅ k, F k := by
  ext g
  simp only [MonoidHom.mem_ker, AdicCompletion.ext_iff, AdicCompletion.proj_toAdicCompletion,
    map_one, QuotientGroup.eq_one_iff, mem_iInf]

/-- The canonical completion homomorphism is injective if and only if the filtration is separated
(`⨅ k, F k = ⊥`). -/
theorem toAdicCompletion_injective_iff (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] :
    Function.Injective (toAdicCompletion F hanti) ↔ ⨅ k, F k = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_toAdicCompletion]

namespace AdicCompletion

variable {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]

/-- Every finite-level projection `AdicCompletion F hanti →* G ⧸ F k` is surjective. -/
theorem proj_surjective (k : ℕ) :
    Function.Surjective (proj (F := F) (hanti := hanti) k) :=
  TauCeti.CompletedGroup.projection_surjective (adicTower F hanti)
    (fun n ↦ adicTower_map_surjective F hanti (homOfLE (Nat.le_succ n)).op) k

/-- The canonical kernel filtration on `AdicCompletion F hanti` whose `k`-th term is the kernel
of the level-`k` projection `AdicCompletion.proj k`. -/
@[expose]
def kerFiltration (k : ℕ) : Subgroup (AdicCompletion F hanti) := (proj k).ker

/-- Explicit equational unfolding of `AdicCompletion.kerFiltration`. -/
theorem kerFiltration_def (k : ℕ) :
    kerFiltration (F := F) (hanti := hanti) k = (proj k).ker := rfl

/-- An element `x : AdicCompletion F hanti` belongs to `kerFiltration k` if and only if its
level-`k` projection equals `1`. -/
@[simp, grind =]
theorem mem_kerFiltration_iff {k : ℕ} {x : AdicCompletion F hanti} :
    x ∈ kerFiltration k ↔ proj k x = 1 := Iff.rfl

/-- Every term of `AdicCompletion.kerFiltration` is a normal subgroup. -/
instance kerFiltration_normal (k : ℕ) :
    (kerFiltration (F := F) (hanti := hanti) k).Normal := MonoidHom.normal_ker (proj k)

/-- The canonical kernel filtration on `AdicCompletion F hanti` is antitone. -/
theorem kerFiltration_antitone :
    Antitone (kerFiltration (F := F) (hanti := hanti)) := by
  intro k l hkl x hx
  rw [mem_kerFiltration_iff] at hx ⊢
  rw [← mapOfLE_proj hkl x, hx, map_one]

/-- The intersection of all terms of `AdicCompletion.kerFiltration` is trivial (`⊥`). -/
@[simp]
theorem iInf_kerFiltration :
    ⨅ k, kerFiltration (F := F) (hanti := hanti) k = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [mem_bot]
  ext k
  simpa only [mem_kerFiltration_iff, map_one] using mem_iInf.mp hx k

/-- The canonical kernel filtration `AdicCompletion.kerFiltration` on `AdicCompletion F hanti` is a
separated filtration. -/
theorem isSeparatedFiltration_kerFiltration :
    IsSeparatedFiltration (kerFiltration (F := F) (hanti := hanti)) :=
  isSeparatedFiltration_iff.mpr iInf_kerFiltration

/-- Pulling back `AdicCompletion.kerFiltration k` along `toAdicCompletion F hanti` recovers
`F k`. -/
@[simp]
theorem comap_toAdicCompletion_kerFiltration (k : ℕ) :
    (kerFiltration k).comap (toAdicCompletion F hanti) = F k := by
  ext g
  simp only [mem_comap, mem_kerFiltration_iff, proj_toAdicCompletion, QuotientGroup.eq_one_iff]

/-- Whenever `F 0 = ⊤`, the degree-zero term of `AdicCompletion.kerFiltration` is `⊤`. -/
@[simp]
theorem kerFiltration_zero_of_eq_top (h0 : F 0 = ⊤) :
    kerFiltration (F := F) (hanti := hanti) 0 = ⊤ := by
  have hsub : Subsingleton (G ⧸ F 0) := QuotientGroup.subsingleton_iff.mpr h0
  exact eq_top_iff.mpr fun x _ ↦ mem_kerFiltration_iff.mpr (Subsingleton.elim _ _)

/-- Whenever `F 0 = ⊤`, `AdicCompletion.kerFiltration` is a principal filtration on
`AdicCompletion F hanti`. -/
theorem isPrincipalFiltration_kerFiltration (h0 : F 0 = ⊤) :
    IsPrincipalFiltration (kerFiltration (F := F) (hanti := hanti)) :=
  (isPrincipalFiltration_iff _).mpr
    ⟨kerFiltration_zero_of_eq_top h0, kerFiltration_antitone, kerFiltration_normal⟩

/-- The truncation isomorphism identifying the quotient of `AdicCompletion F hanti` by its `k`-th
projection kernel with `G ⧸ F k`. -/
noncomputable def quotientKerFiltrationEquiv (k : ℕ) :
    AdicCompletion F hanti ⧸ kerFiltration k ≃* G ⧸ F k :=
  QuotientGroup.quotientKerEquivOfSurjective (proj k) (proj_surjective k)

/-- `AdicCompletion.quotientKerFiltrationEquiv k` sends the coset of `x` to `proj k x`. -/
@[simp]
theorem quotientKerFiltrationEquiv_mk (k : ℕ) (x : AdicCompletion F hanti) :
    quotientKerFiltrationEquiv (F := F) (hanti := hanti) k (QuotientGroup.mk x) = proj k x := by rfl

/-- The inverse of `AdicCompletion.quotientKerFiltrationEquiv k` sends the coset of `g` in `G ⧸ F k`
to the coset of `toAdicCompletion F hanti g`. -/
@[simp]
theorem quotientKerFiltrationEquiv_symm_mk (k : ℕ) (g : G) :
    (quotientKerFiltrationEquiv (F := F) (hanti := hanti) k).symm (g : G ⧸ F k) =
      QuotientGroup.mk (toAdicCompletion F hanti g) := by
  apply (quotientKerFiltrationEquiv (F := F) (hanti := hanti) k).injective
  rw [MulEquiv.apply_symm_apply, quotientKerFiltrationEquiv_mk, proj_toAdicCompletion]

end AdicCompletion

/-- When the filtration `F` stabilizes at `⊥` from some index `N` onward, the canonical completion
homomorphism `toAdicCompletion F hanti` upgrades to a group isomorphism. -/
noncomputable def adicCompletionEquivOfEventuallyBot (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] (hbot : ∃ N, ∀ k, N ≤ k → F k = ⊥) :
    G ≃* AdicCompletion F hanti :=
  let N := hbot.choose
  let hle : F N ≤ (MonoidHom.id G).ker := by rw [hbot.choose_spec N le_rfl, MonoidHom.ker_id]
  let invHom : AdicCompletion F hanti →* G :=
    (QuotientGroup.lift (F N) (MonoidHom.id G) hle).comp (AdicCompletion.proj N)
  { toFun := toAdicCompletion F hanti
    invFun := invHom
    left_inv := fun g ↦ by
      simp only [invHom, MonoidHom.comp_apply, MonoidHom.id_apply,
        AdicCompletion.proj_toAdicCompletion, QuotientGroup.lift_mk]
    right_inv := fun x ↦ by
      ext k
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (AdicCompletion.proj (max N k) x)
      have hprojN : AdicCompletion.proj N x = (g : G ⧸ F N) := by
        rw [← AdicCompletion.mapOfLE_proj (le_max_left N k) x, ← hg,
          TauCeti.QuotientGroup.mapOfLE_mk]
      have hprojk : AdicCompletion.proj k x = (g : G ⧸ F k) := by
        rw [← AdicCompletion.mapOfLE_proj (le_max_right N k) x, ← hg,
          TauCeti.QuotientGroup.mapOfLE_mk]
      simp only [invHom, MonoidHom.comp_apply, MonoidHom.id_apply, hprojN, hprojk,
        QuotientGroup.lift_mk, AdicCompletion.proj_toAdicCompletion]
    map_mul' := map_mul (toAdicCompletion F hanti) }

/-- Evaluating `adicCompletionEquivOfEventuallyBot F hanti hbot` at `g` agrees with
`toAdicCompletion F hanti g`. -/
@[simp]
theorem adicCompletionEquivOfEventuallyBot_apply {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (hbot : ∃ N, ∀ k, N ≤ k → F k = ⊥) (g : G) :
    adicCompletionEquivOfEventuallyBot F hanti hbot g = toAdicCompletion F hanti g := by rfl

/-- Applying `(adicCompletionEquivOfEventuallyBot F hanti hbot).symm` to
`toAdicCompletion F hanti g` recovers `g`. -/
@[simp]
theorem adicCompletionEquivOfEventuallyBot_symm_toAdicCompletion {F : ℕ → Subgroup G}
    {hanti : Antitone F} [∀ n, (F n).Normal] (hbot : ∃ N, ∀ k, N ≤ k → F k = ⊥) (g : G) :
    (adicCompletionEquivOfEventuallyBot F hanti hbot).symm (toAdicCompletion F hanti g) = g :=
  (adicCompletionEquivOfEventuallyBot F hanti hbot).symm_apply_apply g

/-- The coset of `(adicCompletionEquivOfEventuallyBot F hanti hbot).symm x` in `G ⧸ F k` agrees
with `AdicCompletion.proj k x`. -/
@[simp]
theorem proj_adicCompletionEquivOfEventuallyBot_symm {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (hbot : ∃ N, ∀ k, N ≤ k → F k = ⊥) (k : ℕ)
    (x : AdicCompletion F hanti) :
    (((adicCompletionEquivOfEventuallyBot F hanti hbot).symm x : G) : G ⧸ F k) =
      AdicCompletion.proj k x := by
  rw [← AdicCompletion.proj_toAdicCompletion (F := F) (hanti := hanti) k,
    ← adicCompletionEquivOfEventuallyBot_apply hbot, MulEquiv.apply_symm_apply]

/-- For a finite group and a separated antitone normal filtration, `G` is canonically isomorphic
to its filtration-adic completion. -/
noncomputable def adicCompletionEquivOfFinite [Finite G] (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] (hsep : ⨅ k, F k = ⊥) :
    G ≃* AdicCompletion F hanti :=
  adicCompletionEquivOfEventuallyBot F hanti <| by
    exact TauCeti.Subgroup.exists_forall_eq_bot_of_antitone_iInf_eq_bot F hanti hsep

/-- Evaluating `adicCompletionEquivOfFinite F hanti hsep` at `g` agrees with
`toAdicCompletion F hanti g`. -/
@[simp]
theorem adicCompletionEquivOfFinite_apply [Finite G] {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (hsep : ⨅ k, F k = ⊥) (g : G) :
    adicCompletionEquivOfFinite F hanti hsep g = toAdicCompletion F hanti g := by rfl

/-- Applying `(adicCompletionEquivOfFinite F hanti hsep).symm` to `toAdicCompletion F hanti g`
recovers `g`. -/
@[simp]
theorem adicCompletionEquivOfFinite_symm_toAdicCompletion [Finite G] {F : ℕ → Subgroup G}
    {hanti : Antitone F} [∀ n, (F n).Normal] (hsep : ⨅ k, F k = ⊥) (g : G) :
    (adicCompletionEquivOfFinite F hanti hsep).symm (toAdicCompletion F hanti g) = g :=
  (adicCompletionEquivOfFinite F hanti hsep).symm_apply_apply g

private lemma iInf_eq_of_eventually_eq {F : ℕ → Subgroup G} (hanti : Antitone F) (N : Subgroup G)
    (hstab : ∃ N₀, ∀ k, N₀ ≤ k → F k = N) : ⨅ k, F k = N := by
  obtain ⟨N₀, hN₀⟩ := hstab
  refine le_antisymm ((iInf_le F N₀).trans_eq (hN₀ N₀ le_rfl)) (le_iInf fun k ↦ ?_)
  rcases le_or_gt N₀ k with hk | hk
  · exact (hN₀ k hk).ge
  · exact (hN₀ N₀ le_rfl).symm.trans_le (hanti hk.le)

/-- When an antitone normal filtration `F` stabilizes at a normal subgroup `N` from some index
`N₀` onward (`∀ k, N₀ ≤ k → F k = N`), `toAdicCompletion F hanti` descends to a canonical group
isomorphism `G ⧸ N ≃* AdicCompletion F hanti`. -/
noncomputable def adicCompletionEquivQuotientOfEventuallyEq {F : ℕ → Subgroup G}
    (hanti : Antitone F) [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal]
    (hstab : ∃ N₀, ∀ k, N₀ ≤ k → F k = N) :
    G ⧸ N ≃* AdicCompletion F hanti :=
  let N₀ := hstab.choose
  let hN₀ := hstab.choose_spec
  let hle : N ≤ (toAdicCompletion F hanti).ker := by
    rw [ker_toAdicCompletion, iInf_eq_of_eventually_eq hanti N hstab]
  let fwd : G ⧸ N →* AdicCompletion F hanti := QuotientGroup.lift N (toAdicCompletion F hanti) hle
  let bwd : AdicCompletion F hanti →* G ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq (hN₀ N₀ le_rfl)).toMonoidHom.comp (AdicCompletion.proj N₀)
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
      simp only [fwd, bwd, MonoidHom.comp_apply, QuotientGroup.lift_mk,
        AdicCompletion.proj_toAdicCompletion, MulEquiv.coe_toMonoidHom,
        QuotientGroup.quotientMulEquivOfEq_mk]
    right_inv := fun x ↦ by
      ext k
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (AdicCompletion.proj (max N₀ k) x)
      have hprojN₀ : AdicCompletion.proj N₀ x = (g : G ⧸ F N₀) := by
        rw [← AdicCompletion.mapOfLE_proj (le_max_left N₀ k) x, ← hg,
          TauCeti.QuotientGroup.mapOfLE_mk]
      have hprojk : AdicCompletion.proj k x = (g : G ⧸ F k) := by
        rw [← AdicCompletion.mapOfLE_proj (le_max_right N₀ k) x, ← hg,
          TauCeti.QuotientGroup.mapOfLE_mk]
      simp only [fwd, bwd, MonoidHom.comp_apply, hprojN₀, hprojk, MulEquiv.coe_toMonoidHom,
        QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.lift_mk,
        AdicCompletion.proj_toAdicCompletion]
    map_mul' := map_mul fwd }

/-- `adicCompletionEquivQuotientOfEventuallyEq` sends the coset of `g` in `G ⧸ N` to
`toAdicCompletion F hanti g`. -/
@[simp]
theorem adicCompletionEquivQuotientOfEventuallyEq_mk {F : ℕ → Subgroup G}
    {hanti : Antitone F} [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal]
    (hstab : ∃ N₀, ∀ k, N₀ ≤ k → F k = N) (g : G) :
    adicCompletionEquivQuotientOfEventuallyEq hanti N hstab (g : G ⧸ N) =
      toAdicCompletion F hanti g := by rfl

/-- Applying `(adicCompletionEquivQuotientOfEventuallyEq hanti N hstab).symm` to
`toAdicCompletion F hanti g` recovers the coset `(g : G ⧸ N)`. -/
@[simp]
theorem adicCompletionEquivQuotientOfEventuallyEq_symm_toAdicCompletion {F : ℕ → Subgroup G}
    {hanti : Antitone F} [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal]
    (hstab : ∃ N₀, ∀ k, N₀ ≤ k → F k = N) (g : G) :
    (adicCompletionEquivQuotientOfEventuallyEq hanti N hstab).symm
        (toAdicCompletion F hanti g) = (g : G ⧸ N) :=
  (adicCompletionEquivQuotientOfEventuallyEq hanti N hstab).symm_apply_apply (g : G ⧸ N)

/-- When every term of `F` equals a fixed normal subgroup `N`, `toAdicCompletion F hanti` descends
constructively to a canonical group isomorphism `G ⧸ N ≃* AdicCompletion F hanti`. -/
def adicCompletionEquivQuotientOfConst (F : ℕ → Subgroup G) (hanti : Antitone F)
    [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal] (hconst : ∀ k, F k = N) :
    G ⧸ N ≃* AdicCompletion F hanti :=
  let hle : N ≤ (toAdicCompletion F hanti).ker :=
    (ker_toAdicCompletion F hanti).symm ▸ le_iInf fun k ↦ (hconst k).ge
  let fwd : G ⧸ N →* AdicCompletion F hanti := QuotientGroup.lift N (toAdicCompletion F hanti) hle
  let bwd : AdicCompletion F hanti →* G ⧸ N :=
    (QuotientGroup.quotientMulEquivOfEq (hconst 0)).toMonoidHom.comp (AdicCompletion.proj 0)
  { toFun := fwd
    invFun := bwd
    left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
      simp only [fwd, bwd, MonoidHom.comp_apply, QuotientGroup.lift_mk,
        AdicCompletion.proj_toAdicCompletion, MulEquiv.coe_toMonoidHom,
        QuotientGroup.quotientMulEquivOfEq_mk]
    right_inv := fun x ↦ by
      ext k
      refine QuotientGroup.induction_on (C := fun q ↦
          q = AdicCompletion.proj k x →
            AdicCompletion.proj k (fwd (bwd x)) = AdicCompletion.proj k x)
        (AdicCompletion.proj k x) (fun g hg ↦ ?_) rfl
      have hproj0 : AdicCompletion.proj 0 x = (g : G ⧸ F 0) := by
        rw [← AdicCompletion.mapOfLE_proj (Nat.zero_le k) x, ← hg,
          TauCeti.QuotientGroup.mapOfLE_mk]
      simp only [fwd, bwd, MonoidHom.comp_apply, hproj0, ← hg, MulEquiv.coe_toMonoidHom,
        QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.lift_mk,
        AdicCompletion.proj_toAdicCompletion]
    map_mul' := map_mul fwd }

/-- `adicCompletionEquivQuotientOfConst` sends the coset of `g` in `G ⧸ N` to
`toAdicCompletion F hanti g`. -/
@[simp]
theorem adicCompletionEquivQuotientOfConst_mk {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal] (hconst : ∀ k, F k = N) (g : G) :
    adicCompletionEquivQuotientOfConst F hanti N hconst (g : G ⧸ N) =
      toAdicCompletion F hanti g := by rfl

/-- Evaluating `(adicCompletionEquivQuotientOfConst F hanti N hconst).symm` projects to level zero
and rewrites along `F 0 = N`. -/
theorem adicCompletionEquivQuotientOfConst_symm_apply {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal] (hconst : ∀ k, F k = N)
    (x : AdicCompletion F hanti) :
    (adicCompletionEquivQuotientOfConst F hanti N hconst).symm x =
      QuotientGroup.quotientMulEquivOfEq (hconst 0) (AdicCompletion.proj 0 x) := by rfl

/-- Applying `(adicCompletionEquivQuotientOfConst F hanti N hconst).symm` to
`toAdicCompletion F hanti g` recovers the coset `(g : G ⧸ N)`. -/
@[simp]
theorem adicCompletionEquivQuotientOfConst_symm_toAdicCompletion {F : ℕ → Subgroup G}
    {hanti : Antitone F} [∀ n, (F n).Normal] (N : Subgroup G) [N.Normal] (hconst : ∀ k, F k = N)
    (g : G) :
    (adicCompletionEquivQuotientOfConst F hanti N hconst).symm (toAdicCompletion F hanti g) =
      (g : G ⧸ N) :=
  (adicCompletionEquivQuotientOfConst F hanti N hconst).symm_apply_apply (g : G ⧸ N)

end ExactnessAndCompleteness

namespace AdicCompletion

section FunctorialityAndCofinal

variable {G : Type u} [Group G] {H : Type v} [Group H] {K : Type w} [Group K]

/-- For any two source levels `m, n : ℕ` mapping into `F' k` along `f : G →* H`, the induced
quotient homomorphisms agree on the projections of every `x : AdicCompletion F hanti`. -/
theorem quotientMap_proj_eq
    {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {k m n : ℕ} [(F' k).Normal]
    (f : G →* H) (hm : F m ≤ (F' k).comap f) (hn : F n ≤ (F' k).comap f)
    (x : AdicCompletion F hanti) :
    QuotientGroup.map (F m) (F' k) f hm (proj m x) =
      QuotientGroup.map (F n) (F' k) f hn (proj n x) := by
  let M := max m n
  refine QuotientGroup.induction_on (C := fun q ↦
      q = proj M x →
        QuotientGroup.map (F m) (F' k) f hm (proj m x) =
          QuotientGroup.map (F n) (F' k) f hn (proj n x))
    (proj M x) (fun g hg ↦ ?_) rfl
  have hm' : proj m x = (g : G ⧸ F m) := by
    rw [← mapOfLE_proj (le_max_left m n) x, ← hg, TauCeti.QuotientGroup.mapOfLE_mk]
  have hn' : proj n x = (g : G ⧸ F n) := by
    rw [← mapOfLE_proj (le_max_right m n) x, ← hg, TauCeti.QuotientGroup.mapOfLE_mk]
  rw [hm', hn', QuotientGroup.map_mk, QuotientGroup.map_mk]

/-- Reindexed functorial homomorphism `AdicCompletion F hanti →* AdicCompletion F' hanti'` induced
by a group homomorphism `f : G →* H` satisfying `F (ρ k) ≤ (F' k).comap f` along an arbitrary
cutoff function `ρ : ℕ → ℕ`. -/
def mapOfReindex {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ : ℕ → ℕ) (hf : ∀ k, F (ρ k) ≤ (F' k).comap f) :
    AdicCompletion F hanti →* AdicCompletion F' hanti' :=
  lift (fun k ↦ (QuotientGroup.map (F (ρ k)) (F' k) f (hf k)).comp (proj (ρ k)))
    (fun k l hkl ↦ MonoidHom.ext fun x ↦
      (DFunLike.congr_fun
        (TauCeti.QuotientGroup.mapOfLE_comp_map (hanti' hkl) f (hf l)) (proj (ρ l) x)).trans
        (quotientMap_proj_eq f ((hf l).trans (comap_mono (hanti' hkl)))
          (hf k) x))

/-- Projecting `AdicCompletion.mapOfReindex f ρ hf x` to level `k` applies `QuotientGroup.map`
to `proj (ρ k) x`. -/
@[simp]
theorem proj_mapOfReindex {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ : ℕ → ℕ) (hf : ∀ k, F (ρ k) ≤ (F' k).comap f)
    (k : ℕ) (x : AdicCompletion F hanti) :
    proj k (mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ hf x) =
      QuotientGroup.map (F (ρ k)) (F' k) f (hf k) (proj (ρ k) x) :=
  proj_lift _ _ k x

/-- For any cutoff index `n : ℕ` satisfying `F n ≤ (F' k).comap f`, the `k`-th projection of
`mapOfReindex f ρ hf x` equals `QuotientGroup.map (F n) (F' k) f hn (proj n x)`. -/
theorem proj_mapOfReindex_of_le {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ : ℕ → ℕ) (hf : ∀ k, F (ρ k) ≤ (F' k).comap f)
    {k n : ℕ} (hn : F n ≤ (F' k).comap f) (x : AdicCompletion F hanti) :
    proj k (mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ hf x) =
      QuotientGroup.map (F n) (F' k) f hn (proj n x) :=
  (proj_mapOfReindex f ρ hf k x).trans (quotientMap_proj_eq f (hf k) hn x)

/-- Uniqueness of `AdicCompletion.mapOfReindex` with respect to its finite-level quotient
projections. -/
theorem mapOfReindex_unique {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ : ℕ → ℕ) (hf : ∀ k, F (ρ k) ≤ (F' k).comap f)
    (Φ : AdicCompletion F hanti →* AdicCompletion F' hanti')
    (hΦ : ∀ k, (proj k).comp Φ =
      (QuotientGroup.map (F (ρ k)) (F' k) f (hf k)).comp (proj (ρ k))) :
    Φ = mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ hf :=
  lift_unique _ _ Φ hΦ

/-- Cutoff-witness independence: any two functions `ρ₁, ρ₂ : ℕ → ℕ` witnessing filtered continuity
of `f` induce the exact same homomorphism `AdicCompletion F hanti →* AdicCompletion F' hanti'`. -/
theorem mapOfReindex_eq_mapOfReindex {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ₁ ρ₂ : ℕ → ℕ)
    (hf₁ : ∀ k, F (ρ₁ k) ≤ (F' k).comap f) (hf₂ : ∀ k, F (ρ₂ k) ≤ (F' k).comap f) :
    mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ₁ hf₁ =
      mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ₂ hf₂ := by
  ext x k
  rw [proj_mapOfReindex_of_le f ρ₁ hf₁ (hf₂ k) x, proj_mapOfReindex]

/-- Naturality of `AdicCompletion.mapOfReindex` with respect to `toAdicCompletion`. -/
@[simp]
theorem mapOfReindex_toAdicCompletion {F : ℕ → Subgroup G} {hanti : Antitone F}
    [∀ n, (F n).Normal] {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (ρ : ℕ → ℕ) (hf : ∀ k, F (ρ k) ≤ (F' k).comap f) (g : G) :
    mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ hf (toAdicCompletion F hanti g) =
      toAdicCompletion F' hanti' (f g) := by
  ext k
  simp only [proj_mapOfReindex, proj_toAdicCompletion, QuotientGroup.map_mk]

/-- The identity homomorphism with identity cutoff `id : ℕ → ℕ` induces the identity on
`AdicCompletion`. -/
@[simp]
theorem mapOfReindex_id {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    (hf : ∀ k, F (id k) ≤ (F k).comap (MonoidHom.id G) := fun k ↦ (comap_id (F k)).le) :
    mapOfReindex (hanti := hanti) (hanti' := hanti) (MonoidHom.id G) id hf =
      MonoidHom.id (AdicCompletion F hanti) := by
  ext x k
  rw [proj_mapOfReindex, MonoidHom.id_apply]
  exact QuotientGroup.map_id_apply (F k) (hf k) (proj k x)

/-- Composition law for `AdicCompletion.mapOfReindex` along arbitrary cutoff maps `ρ, σ : ℕ → ℕ`. -/
theorem mapOfReindex_comp {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    {F'' : ℕ → Subgroup K} {hanti'' : Antitone F''} [∀ n, (F'' n).Normal]
    (f : G →* H) (g : H →* K) (ρ σ : ℕ → ℕ)
    (hf : ∀ k, F (ρ k) ≤ (F' k).comap f) (hg : ∀ k, F' (σ k) ≤ (F'' k).comap g)
    (hgf : ∀ k, F ((ρ ∘ σ) k) ≤ (F'' k).comap (g.comp f) :=
      fun k ↦ (hf (σ k)).trans ((comap_mono (hg k)).trans_eq (comap_comap (F'' k) g f))) :
    (mapOfReindex (hanti := hanti') (hanti' := hanti'') g σ hg).comp
        (mapOfReindex (hanti := hanti) (hanti' := hanti') f ρ hf) =
      mapOfReindex (hanti := hanti) (hanti' := hanti'') (g.comp f) (ρ ∘ σ) hgf := by
  ext x k
  rw [MonoidHom.comp_apply, proj_mapOfReindex, proj_mapOfReindex, proj_mapOfReindex]
  exact QuotientGroup.map_map (F (ρ (σ k))) (F' (σ k)) (F'' k) f g (hf (σ k)) (hg k) (hgf k)
    (proj (ρ (σ k)) x)

/-- Level-preserving functorial homomorphism on `AdicCompletion` induced by `f : G →* H` satisfying
`∀ k, F k ≤ (F' k).comap f`. -/
def map {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (hf : ∀ k, F k ≤ (F' k).comap f) :
    AdicCompletion F hanti →* AdicCompletion F' hanti' :=
  mapOfReindex f id hf

/-- Explicit equational unfolding of `Subgroup.AdicCompletion.map`. -/
theorem map_def {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (hf : ∀ k, F k ≤ (F' k).comap f) :
    map (hanti := hanti) (hanti' := hanti') f hf =
      mapOfReindex (hanti := hanti) (hanti' := hanti') f id hf := by rfl

/-- Projecting `AdicCompletion.map f hf x` to level `k` agrees with `QuotientGroup.map` at any
valid cutoff `n` with `F n ≤ (F' k).comap f`. -/
theorem proj_map_of_le {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (hf : ∀ k, F k ≤ (F' k).comap f)
    {k n : ℕ} (hn : F n ≤ (F' k).comap f) (x : AdicCompletion F hanti) :
    proj k (map (hanti := hanti) (hanti' := hanti') f hf x) =
      QuotientGroup.map (F n) (F' k) f hn (proj n x) :=
  proj_mapOfReindex_of_le f id hf hn x

/-- Projecting `AdicCompletion.map f hf x` to level `k` applies `QuotientGroup.map` at level
`k`. -/
@[simp]
theorem proj_map {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (hf : ∀ k, F k ≤ (F' k).comap f) (k : ℕ) (x : AdicCompletion F hanti) :
    proj k (map (hanti := hanti) (hanti' := hanti') f hf x) =
      QuotientGroup.map (F k) (F' k) f (hf k) (proj k x) :=
  proj_mapOfReindex f id hf k x

/-- Naturality of `AdicCompletion.map` with respect to `toAdicCompletion`. -/
@[simp]
theorem map_toAdicCompletion {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    (f : G →* H) (hf : ∀ k, F k ≤ (F' k).comap f) (g : G) :
    map (hanti := hanti) (hanti' := hanti') f hf (toAdicCompletion F hanti g) =
      toAdicCompletion F' hanti' (f g) :=
  mapOfReindex_toAdicCompletion f id hf g

/-- Level-preserving functoriality sends the identity homomorphism to the identity on
`AdicCompletion`. -/
@[simp]
theorem map_id {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    (hf : ∀ k, F k ≤ (F k).comap (MonoidHom.id G) := fun k ↦ (comap_id (F k)).le) :
    map (hanti := hanti) (hanti' := hanti) (MonoidHom.id G) hf =
      MonoidHom.id (AdicCompletion F hanti) :=
  mapOfReindex_id hf

/-- Level-preserving functoriality respects homomorphism composition. -/
theorem map_comp {F : ℕ → Subgroup G} {hanti : Antitone F} [∀ n, (F n).Normal]
    {F' : ℕ → Subgroup H} {hanti' : Antitone F'} [∀ n, (F' n).Normal]
    {F'' : ℕ → Subgroup K} {hanti'' : Antitone F''} [∀ n, (F'' n).Normal]
    (f : G →* H) (g : H →* K)
    (hf : ∀ k, F k ≤ (F' k).comap f) (hg : ∀ k, F' k ≤ (F'' k).comap g)
    (hgf : ∀ k, F k ≤ (F'' k).comap (g.comp f) :=
      fun k ↦ (hf k).trans ((comap_mono (hg k)).trans_eq (comap_comap (F'' k) g f))) :
    (map (hanti := hanti') (hanti' := hanti'') g hg).comp
        (map (hanti := hanti) (hanti' := hanti') f hf) =
      map (hanti := hanti) (hanti' := hanti'') (g.comp f) hgf :=
  mapOfReindex_comp f g id id hf hg hgf

/-- Cofinal filtration invariance: mutually cofinal antitone normal filtrations `F₁` and `F₂` on a
group `G` (witnessed by arbitrary cutoff functions `ρ, σ : ℕ → ℕ`) induce canonically isomorphic
filtration-adic completions commuting with `Subgroup.toAdicCompletion`. -/
def congrOfCofinal {F₁ F₂ : ℕ → Subgroup G} (hanti₁ : Antitone F₁) (hanti₂ : Antitone F₂)
    [∀ n, (F₁ n).Normal] [∀ n, (F₂ n).Normal]
    (ρ σ : ℕ → ℕ) (hρ : ∀ k, F₁ (ρ k) ≤ F₂ k) (hσ : ∀ k, F₂ (σ k) ≤ F₁ k) :
    AdicCompletion F₁ hanti₁ ≃* AdicCompletion F₂ hanti₂ :=
  let hf₁ : ∀ k, F₁ (ρ k) ≤ (F₂ k).comap (MonoidHom.id G) :=
    fun k ↦ (hρ k).trans_eq (comap_id (F₂ k)).symm
  let hf₂ : ∀ k, F₂ (σ k) ≤ (F₁ k).comap (MonoidHom.id G) :=
    fun k ↦ (hσ k).trans_eq (comap_id (F₁ k)).symm
  let fwd : AdicCompletion F₁ hanti₁ →* AdicCompletion F₂ hanti₂ :=
    mapOfReindex (MonoidHom.id G) ρ hf₁
  let bwd : AdicCompletion F₂ hanti₂ →* AdicCompletion F₁ hanti₁ :=
    mapOfReindex (MonoidHom.id G) σ hf₂
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      have hcomp : bwd.comp fwd = MonoidHom.id (AdicCompletion F₁ hanti₁) := by
        rw [mapOfReindex_comp (MonoidHom.id G) (MonoidHom.id G) ρ σ hf₁ hf₂]
        simp only [MonoidHom.id_comp]
        rw [mapOfReindex_eq_mapOfReindex (MonoidHom.id G) (ρ ∘ σ) id _
          (fun k ↦ (comap_id (F₁ k)).le), mapOfReindex_id]
      exact DFunLike.congr_fun hcomp x
    right_inv := fun y ↦ by
      have hcomp : fwd.comp bwd = MonoidHom.id (AdicCompletion F₂ hanti₂) := by
        rw [mapOfReindex_comp (MonoidHom.id G) (MonoidHom.id G) σ ρ hf₂ hf₁]
        simp only [MonoidHom.id_comp]
        rw [mapOfReindex_eq_mapOfReindex (MonoidHom.id G) (σ ∘ ρ) id _
          (fun k ↦ (comap_id (F₂ k)).le), mapOfReindex_id]
      exact DFunLike.congr_fun hcomp y
    map_mul' := map_mul fwd }

/-- Projecting `AdicCompletion.congrOfCofinal` to level `k` reduces `proj (ρ k) x` via
`TauCeti.QuotientGroup.mapOfLE (hρ k)`. -/
@[simp]
theorem proj_congrOfCofinal {F₁ F₂ : ℕ → Subgroup G} {hanti₁ : Antitone F₁}
    {hanti₂ : Antitone F₂} [∀ n, (F₁ n).Normal] [∀ n, (F₂ n).Normal]
    (ρ σ : ℕ → ℕ) (hρ : ∀ k, F₁ (ρ k) ≤ F₂ k) (hσ : ∀ k, F₂ (σ k) ≤ F₁ k)
    (k : ℕ) (x : AdicCompletion F₁ hanti₁) :
    proj k (congrOfCofinal hanti₁ hanti₂ ρ σ hρ hσ x) =
      TauCeti.QuotientGroup.mapOfLE (hρ k) (proj (ρ k) x) := by
  change proj k (mapOfReindex (MonoidHom.id G) ρ _ x) = _
  rw [proj_mapOfReindex]
  exact QuotientGroup.induction_on (proj (ρ k) x) fun g ↦ by
    rw [QuotientGroup.map_mk, MonoidHom.id_apply, TauCeti.QuotientGroup.mapOfLE_mk]

/-- Projecting `(AdicCompletion.congrOfCofinal ...).symm` to level `k` reduces `proj (σ k) y` via
`TauCeti.QuotientGroup.mapOfLE (hσ k)`. -/
@[simp]
theorem proj_congrOfCofinal_symm {F₁ F₂ : ℕ → Subgroup G} {hanti₁ : Antitone F₁}
    {hanti₂ : Antitone F₂} [∀ n, (F₁ n).Normal] [∀ n, (F₂ n).Normal]
    (ρ σ : ℕ → ℕ) (hρ : ∀ k, F₁ (ρ k) ≤ F₂ k) (hσ : ∀ k, F₂ (σ k) ≤ F₁ k)
    (k : ℕ) (y : AdicCompletion F₂ hanti₂) :
    proj k ((congrOfCofinal hanti₁ hanti₂ ρ σ hρ hσ).symm y) =
      TauCeti.QuotientGroup.mapOfLE (hσ k) (proj (σ k) y) := by
  change proj k (mapOfReindex (MonoidHom.id G) σ _ y) = _
  rw [proj_mapOfReindex]
  exact QuotientGroup.induction_on (proj (σ k) y) fun g ↦ by
    rw [QuotientGroup.map_mk, MonoidHom.id_apply, TauCeti.QuotientGroup.mapOfLE_mk]

/-- `AdicCompletion.congrOfCofinal` intertwines the canonical completion maps
`toAdicCompletion F₁ hanti₁` and `toAdicCompletion F₂ hanti₂`. -/
@[simp]
theorem congrOfCofinal_toAdicCompletion {F₁ F₂ : ℕ → Subgroup G} {hanti₁ : Antitone F₁}
    {hanti₂ : Antitone F₂} [∀ n, (F₁ n).Normal] [∀ n, (F₂ n).Normal]
    (ρ σ : ℕ → ℕ) (hρ : ∀ k, F₁ (ρ k) ≤ F₂ k) (hσ : ∀ k, F₂ (σ k) ≤ F₁ k) (g : G) :
    congrOfCofinal hanti₁ hanti₂ ρ σ hρ hσ (toAdicCompletion F₁ hanti₁ g) =
      toAdicCompletion F₂ hanti₂ g := by
  ext k
  simp only [proj_congrOfCofinal, proj_toAdicCompletion, TauCeti.QuotientGroup.mapOfLE_mk]

/-- `(AdicCompletion.congrOfCofinal ...).symm` sends `toAdicCompletion F₂ hanti₂ g` to
`toAdicCompletion F₁ hanti₁ g`. -/
@[simp]
theorem congrOfCofinal_symm_toAdicCompletion {F₁ F₂ : ℕ → Subgroup G} {hanti₁ : Antitone F₁}
    {hanti₂ : Antitone F₂} [∀ n, (F₁ n).Normal] [∀ n, (F₂ n).Normal]
    (ρ σ : ℕ → ℕ) (hρ : ∀ k, F₁ (ρ k) ≤ F₂ k) (hσ : ∀ k, F₂ (σ k) ≤ F₁ k) (g : G) :
    (congrOfCofinal hanti₁ hanti₂ ρ σ hρ hσ).symm (toAdicCompletion F₂ hanti₂ g) =
      toAdicCompletion F₁ hanti₁ g := by
  ext k
  simp only [proj_congrOfCofinal_symm, proj_toAdicCompletion, TauCeti.QuotientGroup.mapOfLE_mk]

end FunctorialityAndCofinal

end AdicCompletion

section CanonicalExamples

/-- The pronilpotent completion of a group `G`, defined as the filtration-adic completion along
the lower central series `(⊤ : Subgroup G).lowerCentralSeries`. -/
@[expose]
def LowerCentralAdicCompletion (G : Type u) [Group G] : Type u :=
  AdicCompletion (⊤ : Subgroup G).lowerCentralSeries (⊤ : Subgroup G).lowerCentralSeries_antitone

/-- Group structure on `LowerCentralAdicCompletion`. -/
instance instGroupLowerCentralAdicCompletion (G : Type u) [Group G] :
    Group (LowerCentralAdicCompletion G) :=
  inferInstanceAs (Group (AdicCompletion (⊤ : Subgroup G).lowerCentralSeries
    (⊤ : Subgroup G).lowerCentralSeries_antitone))

/-- The canonical completion homomorphism from `G` into its pronilpotent completion
`LowerCentralAdicCompletion G`. -/
@[expose]
def toLowerCentralAdicCompletion (G : Type u) [Group G] :
    G →* LowerCentralAdicCompletion G :=
  toAdicCompletion (⊤ : Subgroup G).lowerCentralSeries (⊤ : Subgroup G).lowerCentralSeries_antitone

/-- A nilpotent group is canonically isomorphic to its lower-central filtration-adic completion. -/
noncomputable def lowerCentralAdicCompletionEquiv (G : Type u) [Group G] [Group.IsNilpotent G] :
    G ≃* LowerCentralAdicCompletion G :=
  adicCompletionEquivOfEventuallyBot (⊤ : Subgroup G).lowerCentralSeries
    (⊤ : Subgroup G).lowerCentralSeries_antitone <| by
      obtain ⟨N, hN⟩ := nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
      exact ⟨N, fun k hk ↦ le_bot_iff.mp (hN ▸ (⊤ : Subgroup G).lowerCentralSeries_antitone hk)⟩

/-- Evaluating `lowerCentralAdicCompletionEquiv G` at `g` agrees with
`toLowerCentralAdicCompletion G g`. -/
@[simp]
theorem lowerCentralAdicCompletionEquiv_apply {G : Type u} [Group G] [Group.IsNilpotent G]
    (g : G) :
    lowerCentralAdicCompletionEquiv G g = toLowerCentralAdicCompletion G g := by rfl

/-- Applying `(lowerCentralAdicCompletionEquiv G).symm` to `toLowerCentralAdicCompletion G g`
recovers `g`. -/
@[simp]
theorem lowerCentralAdicCompletionEquiv_symm_toLowerCentralAdicCompletion {G : Type u} [Group G]
    [Group.IsNilpotent G] (g : G) :
    (lowerCentralAdicCompletionEquiv G).symm (toLowerCentralAdicCompletion G g) = g :=
  (lowerCentralAdicCompletionEquiv G).symm_apply_apply g

/-- The pro-`p` lower `p`-central completion of a group `G`, defined as the filtration-adic
completion along `(⊤ : Subgroup G).pLowerCentralSeries p`. -/
@[expose]
def PLowerCentralAdicCompletion (p : ℕ) (G : Type u) [Group G] : Type u :=
  AdicCompletion ((⊤ : Subgroup G).pLowerCentralSeries p)
    ((⊤ : Subgroup G).pLowerCentralSeries_antitone p)

/-- Group structure on `PLowerCentralAdicCompletion`. -/
instance instGroupPLowerCentralAdicCompletion (p : ℕ) (G : Type u) [Group G] :
    Group (PLowerCentralAdicCompletion p G) :=
  inferInstanceAs (Group (AdicCompletion ((⊤ : Subgroup G).pLowerCentralSeries p)
    ((⊤ : Subgroup G).pLowerCentralSeries_antitone p)))

/-- The canonical completion homomorphism from `G` into its lower `p`-central completion
`PLowerCentralAdicCompletion p G`. -/
@[expose]
def toPLowerCentralAdicCompletion (p : ℕ) (G : Type u) [Group G] :
    G →* PLowerCentralAdicCompletion p G :=
  toAdicCompletion ((⊤ : Subgroup G).pLowerCentralSeries p)
    ((⊤ : Subgroup G).pLowerCentralSeries_antitone p)

/-- The canonical comparison homomorphism from the pronilpotent completion
`LowerCentralAdicCompletion G` to the lower `p`-central completion
`PLowerCentralAdicCompletion p G`, induced by `(⊤ : Subgroup G).lowerCentralSeries k ≤
(⊤ : Subgroup G).pLowerCentralSeries p k`. -/
def lowerCentralToPLowerCentralAdicCompletion (p : ℕ) (G : Type u) [Group G] :
    LowerCentralAdicCompletion G →* PLowerCentralAdicCompletion p G :=
  AdicCompletion.map
    (hanti := (⊤ : Subgroup G).lowerCentralSeries_antitone)
    (hanti' := (⊤ : Subgroup G).pLowerCentralSeries_antitone p)
    (MonoidHom.id G)
    (fun k ↦ ((⊤ : Subgroup G).lowerCentralSeries_le_pLowerCentralSeries p k).trans_eq
      (comap_id _).symm)

/-- Explicit equational unfolding of `Subgroup.lowerCentralToPLowerCentralAdicCompletion`. -/
theorem lowerCentralToPLowerCentralAdicCompletion_def (p : ℕ) (G : Type u) [Group G] :
    lowerCentralToPLowerCentralAdicCompletion p G =
      AdicCompletion.map
        (hanti := (⊤ : Subgroup G).lowerCentralSeries_antitone)
        (hanti' := (⊤ : Subgroup G).pLowerCentralSeries_antitone p)
        (MonoidHom.id G)
        (fun k ↦ ((⊤ : Subgroup G).lowerCentralSeries_le_pLowerCentralSeries p k).trans_eq
          (comap_id _).symm) := by rfl

/-- Projecting `lowerCentralToPLowerCentralAdicCompletion p G x` to level `k` reduces the
level-`k` pronilpotent projection along the subgroup inclusion into `pLowerCentralSeries p k`. -/
@[simp]
theorem proj_lowerCentralToPLowerCentralAdicCompletion (p : ℕ) {G : Type u} [Group G]
    (k : ℕ) (x : LowerCentralAdicCompletion G) :
    AdicCompletion.proj
        (F := (⊤ : Subgroup G).pLowerCentralSeries p)
        (hanti := (⊤ : Subgroup G).pLowerCentralSeries_antitone p) k
        (lowerCentralToPLowerCentralAdicCompletion p G x) =
      TauCeti.QuotientGroup.mapOfLE
        ((⊤ : Subgroup G).lowerCentralSeries_le_pLowerCentralSeries p k)
        (AdicCompletion.proj
          (F := (⊤ : Subgroup G).lowerCentralSeries)
          (hanti := (⊤ : Subgroup G).lowerCentralSeries_antitone) k x) := by
  let x' : AdicCompletion (⊤ : Subgroup G).lowerCentralSeries
      (⊤ : Subgroup G).lowerCentralSeries_antitone := x
  rw [show AdicCompletion.proj _ (lowerCentralToPLowerCentralAdicCompletion p G x) = _ from
    AdicCompletion.proj_map _ _ k x']
  exact QuotientGroup.induction_on (AdicCompletion.proj k x') fun g ↦ by
    rw [QuotientGroup.map_mk, MonoidHom.id_apply, TauCeti.QuotientGroup.mapOfLE_mk]

/-- `lowerCentralToPLowerCentralAdicCompletion p G` intertwines the canonical maps
`toLowerCentralAdicCompletion G` and `toPLowerCentralAdicCompletion p G`. -/
@[simp]
theorem lowerCentralToPLowerCentralAdicCompletion_toLowerCentralAdicCompletion
    (p : ℕ) {G : Type u} [Group G] (g : G) :
    lowerCentralToPLowerCentralAdicCompletion p G (toLowerCentralAdicCompletion G g) =
      toPLowerCentralAdicCompletion p G g :=
  AdicCompletion.map_toAdicCompletion
    (hanti := (⊤ : Subgroup G).lowerCentralSeries_antitone)
    (hanti' := (⊤ : Subgroup G).pLowerCentralSeries_antitone p)
    (MonoidHom.id G) _ g

/-- Every finite `p`-group (for a prime `p`) is canonically isomorphic to its lower `p`-central
filtration-adic completion. -/
noncomputable def pLowerCentralAdicCompletionEquiv (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    [Finite G] (hG : IsPGroup p G) :
    G ≃* PLowerCentralAdicCompletion p G :=
  adicCompletionEquivOfEventuallyBot ((⊤ : Subgroup G).pLowerCentralSeries p)
    ((⊤ : Subgroup G).pLowerCentralSeries_antitone p) <| by
      obtain ⟨N, hN⟩ := (hG.to_subgroup ⊤).exists_pLowerCentralSeries_eq_bot
      exact ⟨N, fun k hk ↦ le_bot_iff.mp (hN ▸ (⊤ : Subgroup G).pLowerCentralSeries_antitone p hk)⟩

/-- Evaluating `pLowerCentralAdicCompletionEquiv p G hG` at `g` agrees with
`toPLowerCentralAdicCompletion p G g`. -/
@[simp]
theorem pLowerCentralAdicCompletionEquiv_apply {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) (g : G) :
    pLowerCentralAdicCompletionEquiv p G hG g = toPLowerCentralAdicCompletion p G g := by rfl

/-- Applying `(pLowerCentralAdicCompletionEquiv p G hG).symm` to
`toPLowerCentralAdicCompletion p G g` recovers `g`. -/
@[simp]
theorem pLowerCentralAdicCompletionEquiv_symm_toPLowerCentralAdicCompletion {p : ℕ}
    [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) (g : G) :
    (pLowerCentralAdicCompletionEquiv p G hG).symm (toPLowerCentralAdicCompletion p G g) = g :=
  (pLowerCentralAdicCompletionEquiv p G hG).symm_apply_apply g

/-- For a nontrivial group `G`, the constant `⊤` filtration yields a non-injective completion
homomorphism `toAdicCompletion`. -/
theorem not_injective_toAdicCompletion_const_top {G : Type u} [Group G] [Nontrivial G] :
    ¬ Function.Injective (toAdicCompletion (fun _ : ℕ ↦ (⊤ : Subgroup G)) antitone_const) := by
  rw [toAdicCompletion_injective_iff, iInf_const]
  exact top_ne_bot

/-- The dyadic completion homomorphism `Multiplicative ℤ →* AdicCompletion dyadicZFiltration ...`
is injective: the dyadic filtration `Subgroup.dyadicZFiltration` is separated. -/
theorem toAdicCompletion_dyadicZFiltration_injective :
    Function.Injective (toAdicCompletion dyadicZFiltration IsPrincipalFiltration.antitone) := by
  rw [toAdicCompletion_injective_iff, ← isSeparatedFiltration_iff]
  exact isSeparatedFiltration_dyadicZFiltration

private def dyadicThirdApprox : ℕ → ℤ
  | 0 => 0
  | k + 1 => dyadicThirdApprox k + (4 : ℤ) ^ k

private lemma three_mul_dyadicThirdApprox (k : ℕ) :
    3 * dyadicThirdApprox k = (4 : ℤ) ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dyadicThirdApprox, mul_add, ih, pow_succ]; ring

private lemma dyadicThirdApprox_sub_dvd {k l : ℕ} (hkl : k ≤ l) :
    ((2 : ℤ) ^ k) ∣ (dyadicThirdApprox k - dyadicThirdApprox l) := by
  induction hkl with
  | refl => simp
  | @step m hkm ih =>
    rw [show dyadicThirdApprox k - dyadicThirdApprox (m + 1) =
      (dyadicThirdApprox k - dyadicThirdApprox m) - (4 : ℤ) ^ m by simp [dyadicThirdApprox]; ring]
    refine dvd_sub ih ((pow_dvd_pow (2 : ℤ) hkm).trans ⟨(2 : ℤ) ^ m, ?_⟩)
    rw [← mul_pow]
    norm_num

/-- The dyadic completion homomorphism `Multiplicative ℤ →* AdicCompletion dyadicZFiltration ...`
is not surjective: the unit `-1 / 3 ∈ ℤ₂` is realized as a compatible coset thread whose cube is
`-1`, which has no preimage in `ℤ`. -/
theorem not_surjective_toAdicCompletion_dyadicZFiltration :
    ¬ Function.Surjective (toAdicCompletion dyadicZFiltration IsPrincipalFiltration.antitone) := by
  intro hsurj
  let f : ∀ k : ℕ, Multiplicative ℤ →* Multiplicative ℤ ⧸ dyadicZFiltration k :=
    fun k ↦ zpowersHom (Multiplicative ℤ ⧸ dyadicZFiltration k)
      ((Multiplicative.ofAdd (dyadicThirdApprox k) : Multiplicative ℤ) :
        Multiplicative ℤ ⧸ dyadicZFiltration k)
  have hf : ∀ ⦃k l : ℕ⦄ (hkl : k ≤ l),
      (TauCeti.QuotientGroup.mapOfLE (IsPrincipalFiltration.antitone hkl)).comp (f l) = f k := by
    intro k l hkl
    refine MonoidHom.ext fun m ↦ ?_
    simp only [MonoidHom.comp_apply, f, zpowersHom_apply]
    rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow, TauCeti.QuotientGroup.mapOfLE_mk]
    symm
    rw [QuotientGroup.eq_iff_div_mem, mem_dyadicZFiltration_iff, toAdd_div, toAdd_zpow,
      toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, Int.zsmul_eq_mul, Int.zsmul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (dyadicThirdApprox_sub_dvd hkl) (Multiplicative.toAdd m)
  let x : AdicCompletion dyadicZFiltration IsPrincipalFiltration.antitone :=
    AdicCompletion.lift f hf (Multiplicative.ofAdd 1)
  have hx3 : x ^ 3 =
      toAdicCompletion dyadicZFiltration IsPrincipalFiltration.antitone
        (Multiplicative.ofAdd (-1)) := by
    ext k
    rw [map_pow, AdicCompletion.proj_lift, AdicCompletion.proj_toAdicCompletion]
    simp only [f, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem, mem_dyadicZFiltration_iff,
      toAdd_div, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, Int.nsmul_eq_mul, Nat.cast_ofNat,
      three_mul_dyadicThirdApprox, show (4 : ℤ) ^ k - 1 - -1 = (4 : ℤ) ^ k by ring]
    exact ⟨(2 : ℤ) ^ k, by rw [← mul_pow]; norm_num⟩
  obtain ⟨y, hy⟩ := hsurj x
  rw [← hy, ← map_pow] at hx3
  have heq := congrArg Multiplicative.toAdd (toAdicCompletion_dyadicZFiltration_injective hx3)
  rw [toAdd_pow, toAdd_ofAdd, Int.nsmul_eq_mul, Nat.cast_ofNat] at heq
  omega

end CanonicalExamples

end PaperLib.Subgroup
