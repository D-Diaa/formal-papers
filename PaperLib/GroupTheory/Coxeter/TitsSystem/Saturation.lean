module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.GroupTheory.TitsSystem.RankOne

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.QuotientGroup.Map

/-!
# Saturation, Functoriality, Quotients, and Direct Products of Tits Systems

Bourbaki's canonical saturation theory for Tits systems (`TauCeti.TitsSystem`), functorial
constructions (isomorphism transport, normal-core quotients, binary direct products), and linear
saturation witnesses over fields with at least two units.

## Main definitions

- `PaperLib.TitsSystem.torusCore`: the Borel torus core $H_B = \bigcap_{n \in N} n B n^{-1}$.
- `PaperLib.TitsSystem.IsSaturated`: saturation predicate $B \cap N = H_B$.
- `PaperLib.TitsSystem.saturatedNormalizer`: the saturated normalizer $N^* = N \sqcup H_B$.
- `PaperLib.TitsSystem.saturation`: the canonical saturated Tits system $(G, B, N^*, \Phi(S))$.
- `PaperLib.TitsSystem.congr`, `PaperLib.TitsSystem.quotient`, `PaperLib.TitsSystem.prod`:
  isomorphism transport, normal-core quotients, and binary direct products of Tits systems.
- `PaperLib.glTwoSwapTitsSystem`: unsaturated rank-one Tits system on $\mathrm{GL}_2(k)$.

## Main results

- `PaperLib.TitsSystem.isSaturated_saturation`: the canonical saturation is saturated.
- `PaperLib.TitsSystem.subgroupN_le_saturatedNormalizer_of_subgroupB_eq`,
  `PaperLib.TitsSystem.isSaturated_iff_subgroupN_eq_saturatedNormalizer`: Bourbaki's maximality
  characterization of the saturated normalizer.
- `PaperLib.TitsSystem.isSaturated_congr_iff`, `PaperLib.TitsSystem.isSaturated_prod_iff`:
  preservation and reflection of saturation under isomorphisms and binary direct products.
- `PaperLib.isSaturated_glTitsSystem`, `PaperLib.not_isSaturated_glTwoSwapTitsSystem`:
  saturated and unsaturated linear witnesses over fields with $|k^\times| \ge 2$.

## References

- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, Berlin, 2002
  (ISBN 3-540-42650-7), Ch. IV, §2, Ex. 5.
- P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, New York, 2008 (DOI 10.1007/978-0-387-78835-7).
-/

public section
open scoped Pointwise
namespace PaperLib.TitsSystem
open TauCeti

section TorusCore
variable {G : Type*} [Group G]
private lemma mem_map_conj_iff {H : Subgroup G} {g x : G} :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H :=
  Subgroup.mem_map.trans ⟨fun ⟨h, hh, hgh⟩ ↦
      (by rw [← hgh, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group : g⁻¹ * x * g = h) ▸ hh,
    fun hx ↦ ⟨g⁻¹ * x * g, hx, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩

/-- The Borel torus core $H_B = \bigcap_{n \in N} n B n^{-1}$ of a Tits system $(G, B, N, S)$. -/
def torusCore (T : TitsSystem G) : Subgroup G :=
  ⨅ n : T.subgroupN, T.subgroupB.map (MulAut.conj (n : G)).toMonoidHom

/-- Definitional unfolding of `PaperLib.TitsSystem.torusCore`. -/
lemma torusCore_def (T : TitsSystem G) :
    torusCore T = ⨅ n : T.subgroupN, T.subgroupB.map (MulAut.conj (n : G)).toMonoidHom := (rfl)

/-- Membership in `torusCore T` means $n^{-1} g n \in B$ for every $n \in N$. -/
@[grind =] theorem mem_torusCore_iff {T : TitsSystem G} {g : G} :
    g ∈ torusCore T ↔ ∀ n : T.subgroupN, (n : G)⁻¹ * g * (n : G) ∈ T.subgroupB := by
  rw [torusCore_def, Subgroup.mem_iInf]; exact forall_congr' fun _ ↦ mem_map_conj_iff

/-- A Tits system $(G, B, N, S)$ is **saturated** if $B \cap N = \bigcap_{n \in N} n B n^{-1}$. -/
def IsSaturated (T : TitsSystem G) : Prop := torusSubgroup T = torusCore T

/-- Definitional unfolding of `PaperLib.TitsSystem.IsSaturated`. -/
lemma isSaturated_def (T : TitsSystem G) :
    IsSaturated T = (torusSubgroup T = torusCore T) := (rfl)

/-- Characterization of `PaperLib.TitsSystem.IsSaturated` as $B \cap N = H_B$. -/
@[grind =] theorem isSaturated_iff {T : TitsSystem G} :
    IsSaturated T ↔ torusSubgroup T = torusCore T := Iff.rfl

/-- The **saturated normalizer** $N^* = N \sqcup H_B \le G$ of a Tits system $(G, B, N, S)$. -/
def saturatedNormalizer (T : TitsSystem G) : Subgroup G := T.subgroupN ⊔ torusCore T

/-- Definitional unfolding of `PaperLib.TitsSystem.saturatedNormalizer`. -/
lemma saturatedNormalizer_def (T : TitsSystem G) :
    saturatedNormalizer T = T.subgroupN ⊔ torusCore T := (rfl)

/-- The normal core $\mathrm{core}_G(B)$ is contained in the Borel torus core $H_B$. -/
theorem normalCore_subgroupB_le_torusCore (T : TitsSystem G) :
    T.subgroupB.normalCore ≤ torusCore T := by
  rw [Subgroup.normalCore_eq_iInf_map_conj, torusCore_def]; exact le_iInf fun n ↦ iInf_le _ (n : G)

/-- The torus subgroup $T = B \cap N$ is contained in the Borel torus core $H_B$. -/
theorem torusSubgroup_le_torusCore (T : TitsSystem G) : torusSubgroup T ≤ torusCore T :=
  fun _ ht ↦ mem_torusCore_iff.mpr fun n ↦
    torusSubgroup_le_subgroupB T (inv_conj_mem_torusSubgroup n ht)

/-- The Borel torus core $H_B$ is contained in $B$. -/
theorem torusCore_le_subgroupB (T : TitsSystem G) : torusCore T ≤ T.subgroupB := fun _ hh ↦ by
  simpa only [Subgroup.coe_one, inv_one, one_mul, mul_one] using mem_torusCore_iff.mp hh 1

/-- $N$ is contained in the saturated normalizer $N^* = N \sqcup H_B$. -/
theorem subgroupN_le_saturatedNormalizer (T : TitsSystem G) :
    T.subgroupN ≤ saturatedNormalizer T :=
  le_sup_left

/-- $H_B$ is contained in the saturated normalizer $N^* = N \sqcup H_B$. -/
theorem torusCore_le_saturatedNormalizer (T : TitsSystem G) :
    torusCore T ≤ saturatedNormalizer T :=
  le_sup_right

/-- A Tits system is saturated iff $H_B \le B \cap N$. -/
theorem isSaturated_iff_torusCore_le_torusSubgroup {T : TitsSystem G} :
    IsSaturated T ↔ torusCore T ≤ torusSubgroup T :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (torusSubgroup_le_torusCore T) h⟩

/-- A Tits system is saturated iff $H_B \le N$. -/
theorem isSaturated_iff_torusCore_le_subgroupN {T : TitsSystem G} :
    IsSaturated T ↔ torusCore T ≤ T.subgroupN := by
  rw [isSaturated_iff_torusCore_le_torusSubgroup, torusSubgroup_def T, le_inf_iff]
  exact and_iff_right (torusCore_le_subgroupB T)

/-- A Tits system is saturated iff $N^* = N$. -/
theorem isSaturated_iff_saturatedNormalizer_eq {T : TitsSystem G} :
    IsSaturated T ↔ saturatedNormalizer T = T.subgroupN := by
  rw [isSaturated_iff_torusCore_le_subgroupN, saturatedNormalizer_def, sup_eq_left]

/-- Conjugation by any $m \in N$ preserves membership in $H_B$. -/
theorem conj_mem_torusCore {T : TitsSystem G} (m : T.subgroupN) {h : G} (hh : h ∈ torusCore T) :
    (m : G) * h * (m : G)⁻¹ ∈ torusCore T := by
  rw [mem_torusCore_iff] at hh ⊢; intro n
  exact (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group :
    (n : G)⁻¹ * ((m : G) * h * (m : G)⁻¹) * (n : G) =
      ((m⁻¹ * n : T.subgroupN) : G)⁻¹ * h * ((m⁻¹ * n : T.subgroupN) : G)) ▸ hh (m⁻¹ * n)

/-- Every element of $N$ normalizes $H_B$. -/
theorem subgroupN_le_normalizer_torusCore (T : TitsSystem G) :
    T.subgroupN ≤ Subgroup.normalizer (torusCore T : Set G) := fun m hm ↦
  Subgroup.mem_normalizer_iff.mpr fun h ↦ ⟨conj_mem_torusCore ⟨m, hm⟩, fun hmh ↦
    (by group : m⁻¹ * (m * h * m⁻¹) * (m⁻¹)⁻¹ = h) ▸ conj_mem_torusCore ⟨m⁻¹, inv_mem hm⟩ hmh⟩

/-- Every element of $N^* = N \sqcup H_B$ normalizes $H_B$. -/
theorem saturatedNormalizer_le_normalizer_torusCore (T : TitsSystem G) :
    saturatedNormalizer T ≤ Subgroup.normalizer (torusCore T : Set G) :=
  sup_le (subgroupN_le_normalizer_torusCore T) Subgroup.le_normalizer

/-- Regarded as a subgroup of $N^*$, the Borel torus core $H_B$ is normal in $N^*$. -/
instance torusCore_subgroupOf_saturatedNormalizer_normal (T : TitsSystem G) :
    ((torusCore T).subgroupOf (saturatedNormalizer T)).Normal where
  conj_mem h hh x := (Subgroup.mem_normalizer_iff.mp
    (saturatedNormalizer_le_normalizer_torusCore T x.2) h).mp hh

/-- Pointwise factorization $N^* = N \cdot H_B$. -/
theorem mem_saturatedNormalizer_iff_exists_mul {T : TitsSystem G} {x : G} :
    x ∈ saturatedNormalizer T ↔ ∃ n ∈ T.subgroupN, ∃ h ∈ torusCore T, n * h = x := by
  rw [← SetLike.mem_coe, saturatedNormalizer_def, Subgroup.coe_mul_of_left_le_normalizer_right
    T.subgroupN (torusCore T) (subgroupN_le_normalizer_torusCore T), Set.mem_mul]; rfl

/-- Reversed pointwise factorization $N^* = H_B \cdot N$. -/
theorem mem_saturatedNormalizer_iff_exists_mul_right {T : TitsSystem G} {x : G} :
    x ∈ saturatedNormalizer T ↔ ∃ h ∈ torusCore T, ∃ n ∈ T.subgroupN, h * n = x := by
  rw [← SetLike.mem_coe, saturatedNormalizer_def, sup_comm,
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (subgroupN_le_normalizer_torusCore T),
    Set.mem_mul]; rfl

/-- The intersection $B \cap N^*$ equals the Borel torus core $H_B$. -/
@[simp] theorem subgroupB_inf_saturatedNormalizer (T : TitsSystem G) :
    T.subgroupB ⊓ saturatedNormalizer T = torusCore T := by
  refine le_antisymm ?_
    (le_inf (torusCore_le_subgroupB T) (torusCore_le_saturatedNormalizer T))
  intro x ⟨hxB, hxN⟩; obtain ⟨n, hn, h, hh, rfl⟩ := mem_saturatedNormalizer_iff_exists_mul.mp hxN
  have hnB : n ∈ T.subgroupB := by
    simpa only [mul_inv_cancel_right] using
      T.subgroupB.mul_mem hxB (T.subgroupB.inv_mem (torusCore_le_subgroupB T hh))
  exact (torusCore T).mul_mem
    (torusSubgroup_le_torusCore T (mem_torusSubgroup_iff.mpr ⟨hnB, hn⟩)) hh

/-- Inside $N^*$, the subgroup $B \cap N^*$ coincides with $H_B$ viewed as a subgroup of $N^*$. -/
@[simp] theorem subgroupB_subgroupOf_saturatedNormalizer (T : TitsSystem G) :
    T.subgroupB.subgroupOf (saturatedNormalizer T) =
      (torusCore T).subgroupOf (saturatedNormalizer T) := by
  ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    ← subgroupB_inf_saturatedNormalizer T, Subgroup.mem_inf]; exact (and_iff_left x.2).symm

/-- Regarded inside $N^*$, the intersection $B \cap N^*$ is normal in $N^*$. -/
instance subgroupB_subgroupOf_saturatedNormalizer_normal (T : TitsSystem G) :
    (T.subgroupB.subgroupOf (saturatedNormalizer T)).Normal := by
  rw [subgroupB_subgroupOf_saturatedNormalizer T]; infer_instance

/-- Intersecting $N^*$-conjugates of $B$ produces the same Borel torus core $H_B$. -/
theorem iInf_conj_subgroupB_saturatedNormalizer (T : TitsSystem G) :
    (⨅ x : saturatedNormalizer T, T.subgroupB.map (MulAut.conj (x : G)).toMonoidHom) =
      torusCore T := by
  refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
  · rw [torusCore_def]; exact le_iInf fun n ↦
      iInf_le (fun x : saturatedNormalizer T ↦ T.subgroupB.map (MulAut.conj (x : G)).toMonoidHom)
        ⟨n, subgroupN_le_saturatedNormalizer T n.2⟩
  · obtain ⟨n, hn, h, hh, hx⟩ := mem_saturatedNormalizer_iff_exists_mul.mp x.2
    have hhB' : h ∈ T.subgroupB := torusCore_le_subgroupB T hh
    have hhB : T.subgroupB.map (MulAut.conj h).toMonoidHom = T.subgroupB := by
      ext g; rw [mem_map_conj_iff]
      exact ⟨fun hg ↦ (by group : h * (h⁻¹ * g * h) * h⁻¹ = g) ▸
          T.subgroupB.mul_mem (T.subgroupB.mul_mem hhB' hg) (T.subgroupB.inv_mem hhB'),
        fun hg ↦ T.subgroupB.mul_mem (T.subgroupB.mul_mem (T.subgroupB.inv_mem hhB') hg) hhB'⟩
    rw [← hx, ← Subgroup.map_conj_map_conj, hhB, torusCore_def]
    exact iInf_le (fun m : T.subgroupN ↦ T.subgroupB.map (MulAut.conj (m : G)).toMonoidHom) ⟨n, hn⟩

private lemma quotientGroup_map_injective {A B : Type*} [Group A] [Group B]
    (N : Subgroup A) [N.Normal] (M : Subgroup B) [M.Normal] (f : A →* B) (h : N ≤ M.comap f)
    (hle : M.comap f ≤ N) : Function.Injective (QuotientGroup.map N M f h) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
  exact (QuotientGroup.eq_one_iff x).mpr (hle hq)

private lemma intersection_le_comap_saturatedNormalizer (T : TitsSystem G) :
    T.intersection ≤ (T.subgroupB.subgroupOf (saturatedNormalizer T)).comap
      (Subgroup.inclusion (subgroupN_le_saturatedNormalizer T)) := fun _ hn ↦ hn

private def saturationWeylHom (T : TitsSystem G) :
    T.WeylGroup →*
      saturatedNormalizer T ⧸ T.subgroupB.subgroupOf (saturatedNormalizer T) :=
  QuotientGroup.map T.intersection (T.subgroupB.subgroupOf (saturatedNormalizer T))
    (Subgroup.inclusion (subgroupN_le_saturatedNormalizer T))
    (intersection_le_comap_saturatedNormalizer T)

private theorem saturationWeylHom_bijective (T : TitsSystem G) :
    Function.Bijective (saturationWeylHom T) := by
  refine ⟨quotientGroup_map_injective _ _ _ _ fun _ hx ↦ hx, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n, hn, h, hh, hx⟩ := mem_saturatedNormalizer_iff_exists_mul.mp x.2
  refine ⟨QuotientGroup.mk ⟨n, hn⟩, ?_⟩
  rw [saturationWeylHom, QuotientGroup.map_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change n⁻¹ * (x : G) ∈ T.subgroupB; rw [← hx, inv_mul_cancel_left]
  exact torusCore_le_subgroupB T hh

/-- Canonical Weyl isomorphism $\Phi : W \xrightarrow{\sim} N^* / (B \cap N^*)$. -/
noncomputable def saturationWeylEquiv (T : TitsSystem G) :
    T.WeylGroup ≃*
      saturatedNormalizer T ⧸ T.subgroupB.subgroupOf (saturatedNormalizer T) :=
  MulEquiv.ofBijective (saturationWeylHom T) (saturationWeylHom_bijective T)

/-- `saturationWeylEquiv T` sends the Weyl class of $n \in N$ to the class of $n$ in
$N^* / (B \cap N^*)$. -/
@[simp] theorem saturationWeylEquiv_mk (T : TitsSystem G) (n : T.subgroupN) :
    saturationWeylEquiv T (QuotientGroup.mk n) =
      QuotientGroup.mk ⟨n, subgroupN_le_saturatedNormalizer T n.2⟩ :=
  QuotientGroup.map_mk T.intersection (T.subgroupB.subgroupOf (saturatedNormalizer T)) _
    (intersection_le_comap_saturatedNormalizer T) n

/-- For $x = n h \in N^*$ with $n \in N$ and $h \in H_B$, $\Phi^{-1}(\bar{x}) = \bar{n}$. -/
theorem saturationWeylEquiv_symm_mk_of_mul_eq {T : TitsSystem G} {x : saturatedNormalizer T}
    {n : T.subgroupN} {h : G} (hh : h ∈ torusCore T) (hx : (n : G) * h = x) :
    (saturationWeylEquiv T).symm (QuotientGroup.mk x) = QuotientGroup.mk n :=
  (saturationWeylEquiv T).injective <| by
    rw [MulEquiv.apply_symm_apply, saturationWeylEquiv_mk, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    change (x : G)⁻¹ * n ∈ T.subgroupB
    exact (by rw [← hx]; group : (x : G)⁻¹ * n = h⁻¹) ▸
      T.subgroupB.inv_mem (torusCore_le_subgroupB T hh)

/-- `(saturationWeylEquiv T).symm` sends the class of $n \in N \le N^*$ in $N^* / (B \cap N^*)$
back to the Weyl class of $n$. -/
@[simp] theorem saturationWeylEquiv_symm_mk (T : TitsSystem G) (n : T.subgroupN) :
    (saturationWeylEquiv T).symm (QuotientGroup.mk ⟨n, subgroupN_le_saturatedNormalizer T n.2⟩) =
      QuotientGroup.mk n := by
  rw [← saturationWeylEquiv_mk T n, MulEquiv.symm_apply_apply]
end TorusCore
section FunctorialHelper
private lemma map_closure_eq_top_of_surjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S : Set G₁} (hS : Subgroup.closure S = ⊤) {f : G₁ →* G₂} (hf : Function.Surjective f) :
    Subgroup.closure (f '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, hS]; exact Subgroup.map_top_of_surjective f hf

private lemma image_doubleCoset_hom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (B : Subgroup G) (g : G) :
    f '' DoubleCoset.doubleCoset g B B = DoubleCoset.doubleCoset (f g) (B.map f) (B.map f) := by
  ext y; simp only [Set.mem_image, DoubleCoset.mem_doubleCoset, SetLike.mem_coe, Subgroup.mem_map]
  exact ⟨fun ⟨_, ⟨b₁, hb₁, b₂, hb₂, h⟩, hy⟩ ↦
      ⟨f b₁, ⟨b₁, hb₁, rfl⟩, f b₂, ⟨b₂, hb₂, rfl⟩, hy ▸ h ▸ by rw [map_mul, map_mul]⟩,
    fun ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hy⟩ ↦
      ⟨b₁ * g * b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, hy ▸ by rw [map_mul, map_mul]⟩⟩

private lemma doubleCoset_mul_map_subset {G H : Type*} [Group G] [Group H] (f : G →* H)
    {B : Subgroup G} {r w : G}
    (hmul : DoubleCoset.doubleCoset r B B * DoubleCoset.doubleCoset w B B ⊆
      DoubleCoset.doubleCoset (r * w) B B ∪ DoubleCoset.doubleCoset w B B) :
    DoubleCoset.doubleCoset (f r) (B.map f) (B.map f) *
        DoubleCoset.doubleCoset (f w) (B.map f) (B.map f) ⊆
      DoubleCoset.doubleCoset (f (r * w)) (B.map f) (B.map f) ∪
        DoubleCoset.doubleCoset (f w) (B.map f) (B.map f) := by
  rw [← image_doubleCoset_hom, ← image_doubleCoset_hom, ← image_doubleCoset_hom,
    ← Set.image_mul f, ← Set.image_union]; exact Set.image_mono hmul

private lemma comap_map_eq_self_of_ker_le {G H : Type*} [Group G] [Group H] {f : G →* H}
    {B : Subgroup G} (hker : f.ker ≤ B) : (B.map f).comap f = B := by
  rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker]

private lemma comap_map_intersection_eq {G H : Type*} [Group G] [Group H] (T : TitsSystem G)
    {f : G →* H} (hker : f.ker ≤ T.subgroupB) :
    ((T.subgroupB.map f).subgroupOf (T.subgroupN.map f)).comap (f.subgroupMap T.subgroupN) =
      T.intersection := by
  ext n; rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, T.mem_intersection]
  change f n ∈ T.subgroupB.map f ↔ (n : G) ∈ T.subgroupB
  rw [← Subgroup.mem_comap, comap_map_eq_self_of_ker_le hker]

private lemma map_intersection_normal {G H : Type*} [Group G] [Group H] (T : TitsSystem G)
    {f : G →* H} (hker : f.ker ≤ T.subgroupB) :
    ((T.subgroupB.map f).subgroupOf (T.subgroupN.map f)).Normal := by
  have hmap : T.intersection.map (f.subgroupMap T.subgroupN) =
      (T.subgroupB.map f).subgroupOf (T.subgroupN.map f) :=
    comap_map_intersection_eq T hker ▸
      Subgroup.map_comap_eq_self_of_surjective (f.subgroupMap_surjective T.subgroupN) _
  exact hmap ▸ Subgroup.Normal.map inferInstance _ (f.subgroupMap_surjective T.subgroupN)

private lemma map_closure_union_eq_top {G H : Type*} [Group G] [Group H] (T : TitsSystem G)
    {f : G →* H} (hf : Function.Surjective f) :
    Subgroup.closure ((T.subgroupB.map f : Set H) ∪ (T.subgroupN.map f : Set H)) = ⊤ := by
  rw [Subgroup.coe_map, Subgroup.coe_map, ← Set.image_union]
  exact map_closure_eq_top_of_surjective T.closure_subgroupB_union_subgroupN hf

private lemma map_simple_axioms {G H : Type*} [Group G] [Group H] (T : TitsSystem G)
    (f : G →* H) (hker : f.ker ≤ T.subgroupB)
    [hN : ((T.subgroupB.map f).subgroupOf (T.subgroupN.map f)).Normal]
    (ψ : T.WeylGroup →*
      (T.subgroupN.map f) ⧸ (T.subgroupB.map f).subgroupOf (T.subgroupN.map f))
    (hψ : ∀ n : T.subgroupN,
      ψ (QuotientGroup.mk n) = QuotientGroup.mk (f.subgroupMap T.subgroupN n)) :
    (∀ s ∈ ψ '' T.simple, ∃ r : T.subgroupN.map f,
        QuotientGroup.mk r = s ∧ (r * r : T.subgroupN.map f).1 ∈ T.subgroupB.map f) ∧
      (∀ s ∈ ψ '' T.simple, ∃ r : T.subgroupN.map f, QuotientGroup.mk r = s ∧
        ∀ w : T.subgroupN.map f,
          DoubleCoset.doubleCoset (r : H) (T.subgroupB.map f) (T.subgroupB.map f) *
              DoubleCoset.doubleCoset (w : H) (T.subgroupB.map f) (T.subgroupB.map f) ⊆
            DoubleCoset.doubleCoset ((r * w : T.subgroupN.map f) : H)
                (T.subgroupB.map f) (T.subgroupB.map f) ∪
              DoubleCoset.doubleCoset (w : H) (T.subgroupB.map f) (T.subgroupB.map f)) ∧
      (∀ s ∈ ψ '' T.simple, ∃ r : T.subgroupN.map f, QuotientGroup.mk r = s ∧
        ∃ b : T.subgroupB.map f, (r : H) * b * (r : H)⁻¹ ∉ T.subgroupB.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨s₀, hs₀, rfl⟩; obtain ⟨r, rfl, hr⟩ := T.exists_simpleRep_mul_self_mem s₀ hs₀
    exact ⟨f.subgroupMap T.subgroupN r, (hψ r).symm,
      by rw [← map_mul]; exact ⟨(r * r : T.subgroupN), hr, rfl⟩⟩
  · rintro _ ⟨s₀, hs₀, rfl⟩; obtain ⟨r, rfl, hmul⟩ := T.mul_doubleCoset_subset s₀ hs₀
    refine ⟨f.subgroupMap T.subgroupN r, (hψ r).symm, fun w' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := f.subgroupMap_surjective T.subgroupN w'
    rw [← map_mul]; exact doubleCoset_mul_map_subset f (hmul w)
  · rintro _ ⟨s₀, hs₀, rfl⟩; obtain ⟨r, rfl, b, hb⟩ := T.exists_conj_not_mem s₀ hs₀
    refine ⟨f.subgroupMap T.subgroupN r, (hψ r).symm, ⟨f b, ⟨b, b.2, rfl⟩⟩, fun hmem ↦ hb ?_⟩
    have hpre : (r : G) * b * (r : G)⁻¹ ∈ (T.subgroupB.map f).comap f := by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hmem
    rwa [comap_map_eq_self_of_ker_le hker] at hpre

private lemma closure_inl_inr_eq_top {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {U : Set (G₁ × G₂)}
    (h₁ : Subgroup.closure S₁ = ⊤) (h₂ : Subgroup.closure S₂ = ⊤)
    (hu₁ : MonoidHom.inl G₁ G₂ '' S₁ ⊆ U) (hu₂ : MonoidHom.inr G₁ G₂ '' S₂ ⊆ U) :
    Subgroup.closure U = ⊤ := by
  have hl : (MonoidHom.inl G₁ G₂).range ≤ Subgroup.closure U := by
    rw [← Subgroup.map_top, ← h₁, MonoidHom.map_closure, Subgroup.closure_le]
    exact hu₁.trans Subgroup.subset_closure
  have hr : (MonoidHom.inr G₁ G₂).range ≤ Subgroup.closure U := by
    rw [← Subgroup.map_top, ← h₂, MonoidHom.map_closure, Subgroup.closure_le]
    exact hu₂.trans Subgroup.subset_closure
  refine eq_top_iff.mpr fun ⟨g₁, g₂⟩ _ ↦ ?_
  rw [(by simp : (g₁, g₂) = MonoidHom.inl G₁ G₂ g₁ * MonoidHom.inr G₁ G₂ g₂)]
  exact mul_mem (hl ⟨g₁, rfl⟩) (hr ⟨g₂, rfl⟩)
end FunctorialHelper
section SaturationAndMaximality
variable {G : Type*} [Group G]
private lemma doubleCoset_eq_of_mk_eq_saturationWeylEquiv (T : TitsSystem G)
    {x : saturatedNormalizer T} {n : T.subgroupN}
    (hx : (QuotientGroup.mk x : saturatedNormalizer T ⧸
      T.subgroupB.subgroupOf (saturatedNormalizer T)) =
        saturationWeylEquiv T (QuotientGroup.mk n)) :
    DoubleCoset.doubleCoset (x : G) T.subgroupB T.subgroupB =
      DoubleCoset.doubleCoset (n : G) T.subgroupB T.subgroupB := by
  rw [saturationWeylEquiv_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hx
  exact (DoubleCoset.doubleCoset_eq_of_mem <|
    DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, (x : G)⁻¹ * n, hx, by group⟩).symm

/-- The canonical **saturation** $(G, B, N^*, \Phi(S))$ of a Tits system $(G, B, N, S)$. -/
@[expose] noncomputable def saturation (T : TitsSystem G) : TitsSystem G where
  subgroupB := T.subgroupB
  subgroupN := saturatedNormalizer T
  closure_subgroupB_union_subgroupN := top_unique <|
    T.closure_subgroupB_union_subgroupN.ge.trans <|
      Subgroup.closure_mono <| Set.union_subset_union_right _ (subgroupN_le_saturatedNormalizer T)
  intersection_normal := inferInstance
  simple := saturationWeylEquiv T '' T.simple
  closure_simple := by
    dsimp only; rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, T.closure_simple]
    exact Subgroup.map_top_of_surjective _ (saturationWeylEquiv T).surjective
  exists_simpleRep_mul_self_mem _ hs := by
    obtain ⟨s₀, hs₀, rfl⟩ := hs; obtain ⟨r, rfl, hr⟩ := T.exists_simpleRep_mul_self_mem s₀ hs₀
    exact ⟨⟨r, subgroupN_le_saturatedNormalizer T r.2⟩, (saturationWeylEquiv_mk T r).symm, hr⟩
  mul_doubleCoset_subset _ hs := by
    obtain ⟨s₀, hs₀, rfl⟩ := hs; obtain ⟨r, rfl, hmul⟩ := T.mul_doubleCoset_subset s₀ hs₀
    refine ⟨⟨r, subgroupN_le_saturatedNormalizer T r.2⟩, (saturationWeylEquiv_mk T r).symm,
      fun x ↦ ?_⟩
    obtain ⟨n, hn, h, hh, hx⟩ := mem_saturatedNormalizer_iff_exists_mul.mp x.2
    let n' : T.subgroupN := ⟨n, hn⟩
    let rx : saturatedNormalizer T := ⟨r, subgroupN_le_saturatedNormalizer T r.2⟩ * x
    have hrx : ((r * n' : T.subgroupN) : G) * h = rx := by
      change ((r : G) * n) * h = (r : G) * x; rw [mul_assoc, hx]
    have hcell_x := doubleCoset_eq_of_mk_eq_saturationWeylEquiv T <|
      (saturationWeylEquiv T).symm_apply_eq.mp
        (saturationWeylEquiv_symm_mk_of_mul_eq (n := n') hh hx)
    have hcell_rx := doubleCoset_eq_of_mk_eq_saturationWeylEquiv T (x := rx) <|
      (saturationWeylEquiv T).symm_apply_eq.mp
        (saturationWeylEquiv_symm_mk_of_mul_eq (n := r * n') hh hrx)
    change DoubleCoset.doubleCoset (r : G) T.subgroupB T.subgroupB *
        DoubleCoset.doubleCoset (x : G) T.subgroupB T.subgroupB ⊆
      DoubleCoset.doubleCoset (rx : G) T.subgroupB T.subgroupB ∪
        DoubleCoset.doubleCoset (x : G) T.subgroupB T.subgroupB
    rw [hcell_x, hcell_rx]; exact hmul n'
  exists_conj_not_mem _ hs := by
    obtain ⟨s₀, hs₀, rfl⟩ := hs; obtain ⟨r, rfl, b, hb⟩ := T.exists_conj_not_mem s₀ hs₀
    exact ⟨⟨r, subgroupN_le_saturatedNormalizer T r.2⟩, (saturationWeylEquiv_mk T r).symm, b, hb⟩

/-- The Borel subgroup of `saturation T` is `T.subgroupB`. -/
@[simp] theorem saturation_subgroupB (T : TitsSystem G) :
    (saturation T).subgroupB = T.subgroupB :=
  (rfl)

/-- The normalizer subgroup of `saturation T` is `saturatedNormalizer T`. -/
@[simp] theorem saturation_subgroupN (T : TitsSystem G) :
    (saturation T).subgroupN = saturatedNormalizer T := (rfl)

/-- The simple reflections of `saturation T` are the image of `T.simple` under
`saturationWeylEquiv T`. -/
@[simp] theorem saturation_simple (T : TitsSystem G) :
    (saturation T).simple = saturationWeylEquiv T '' T.simple := (rfl)

/-- The torus subgroup $B \cap N^*$ of `saturation T` equals `torusCore T`. -/
@[simp] theorem saturation_torusSubgroup (T : TitsSystem G) :
    torusSubgroup (saturation T) = torusCore T := by
  rw [torusSubgroup_def (saturation T), saturation_subgroupB, saturation_subgroupN,
    subgroupB_inf_saturatedNormalizer T]

/-- The Borel torus core of `saturation T` coincides with `torusCore T`. -/
@[simp] theorem saturation_torusCore (T : TitsSystem G) :
    torusCore (saturation T) = torusCore T := by
  rw [torusCore_def, saturation_subgroupB, saturation_subgroupN]
  exact iInf_conj_subgroupB_saturatedNormalizer T

/-- The canonical saturation $(G, B, N^*, S^*)$ of any Tits system is saturated. -/
@[simp] theorem isSaturated_saturation (T : TitsSystem G) : IsSaturated (saturation T) := by
  rw [isSaturated_iff, saturation_torusSubgroup, saturation_torusCore]

/-- Forming the saturated normalizer is idempotent: $(N^*)^* = N^*$. -/
@[simp] theorem saturation_saturatedNormalizer (T : TitsSystem G) :
    saturatedNormalizer (saturation T) = saturatedNormalizer T := by
  rw [isSaturated_iff_saturatedNormalizer_eq.mp (isSaturated_saturation T),
    saturation_subgroupN]

/-- The saturation preserves every Bruhat cell: $C^*(\Phi(w)) = C(w)$ for all $w \in W$. -/
@[simp] theorem saturation_bruhatCell (T : TitsSystem G) (w : T.WeylGroup) :
    (saturation T).bruhatCell (saturationWeylEquiv T w) = T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  let n' : (saturation T).subgroupN := ⟨n, subgroupN_le_saturatedNormalizer T n.2⟩
  have hmk : saturationWeylEquiv T (QuotientGroup.mk n) =
      (QuotientGroup.mk n' : (saturation T).WeylGroup) := saturationWeylEquiv_mk T n
  rw [hmk, (saturation T).bruhatCell_mk, T.bruhatCell_mk, saturation_subgroupB]

/-- Standard parabolic subgroups of `saturation T` coincide with those of `T`. -/
@[simp] theorem saturation_standardParabolic (T : TitsSystem G) (J : Set T.simple) :
    (saturation T).standardParabolic
      (Subtype.val ⁻¹' (saturationWeylEquiv T '' (Subtype.val '' J))) =
      T.standardParabolic J := by
  refine le_antisymm ((saturation T).standardParabolic_le_iff _ _ |>.mpr
    ⟨T.subgroupB_le_standardParabolic J, ?_⟩)
    (T.standardParabolic_le_iff _ _ |>.mpr
      ⟨(saturation T).subgroupB_le_standardParabolic _, fun s₀ hs₀ ↦ ?_⟩)
  · rintro s ⟨_, ⟨s₀, hs₀, rfl⟩, hs_eq⟩
    have hcell : (saturation T).bruhatCell (s : (saturation T).WeylGroup) =
        T.bruhatCell (s₀ : T.WeylGroup) := hs_eq ▸ saturation_bruhatCell T s₀
    exact hcell ▸ T.bruhatCell_subset_standardParabolic hs₀
  · rw [← saturation_bruhatCell T s₀]
    exact (saturation T).bruhatCell_subset_standardParabolic
      (s := ⟨saturationWeylEquiv T s₀.1, ⟨s₀.1, s₀.2, rfl⟩⟩) ⟨s₀, ⟨s₀, hs₀, rfl⟩, rfl⟩

/-- `saturation T` is irreducible iff `T` is irreducible. -/
@[simp] theorem isIrreducible_saturation_iff (T : TitsSystem G) :
    (saturation T).IsIrreducible ↔ T.IsIrreducible := by
  refine ⟨fun h ↦ h.of_mulEquiv (saturationWeylEquiv T) ?_,
    fun h ↦ h.of_mulEquiv (saturationWeylEquiv T).symm ?_⟩
  · ext w; exact (saturationWeylEquiv T).injective.mem_set_image
  · ext w
    change (saturationWeylEquiv T).symm w ∈ T.simple ↔ w ∈ saturationWeylEquiv T '' T.simple
    exact ⟨fun hw ↦
        ⟨(saturationWeylEquiv T).symm w, hw, (saturationWeylEquiv T).apply_symm_apply w⟩,
      fun ⟨s₀, hs₀, h_eq⟩ ↦ h_eq ▸ ((saturationWeylEquiv T).symm_apply_apply s₀).symm ▸ hs₀⟩

/-- **Bourbaki's maximality**: if $M$ shares $B$ with $T$ and $N \le M_N$, then $M_N \le N^*$. -/
theorem subgroupN_le_saturatedNormalizer_of_subgroupB_eq {T M : TitsSystem G}
    (hB : M.subgroupB = T.subgroupB) (hN : T.subgroupN ≤ M.subgroupN) :
    M.subgroupN ≤ saturatedNormalizer T := by
  intro m hm; obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset m
  let mM : M.subgroupN := ⟨m, hm⟩; let nM : M.subgroupN := ⟨n, hN n.2⟩
  have hmk : (QuotientGroup.mk mM : M.WeylGroup) = QuotientGroup.mk nM :=
    M.bruhatCell_injective <| by
      rw [M.bruhatCell_mk, M.bruhatCell_mk, hB]; exact DoubleCoset.doubleCoset_eq_of_mem hn
  have ht_mem : (n : G)⁻¹ * m ∈ torusSubgroup M :=
    mem_torusSubgroup_iff.mpr ⟨(M.mem_intersection _).mp (QuotientGroup.eq.mp hmk.symm),
      (nM⁻¹ * mM).2⟩
  have ht_core : (n : G)⁻¹ * m ∈ torusCore T := mem_torusCore_iff.mpr fun n' ↦
    hB ▸ torusSubgroup_le_subgroupB M (inv_conj_mem_torusSubgroup (T := M) ⟨n', hN n'.2⟩ ht_mem)
  exact mem_saturatedNormalizer_iff_exists_mul.mpr
    ⟨n, n.2, (n : G)⁻¹ * m, ht_core, mul_inv_cancel_left (n : G) m⟩

/-- Any Tits system $M$ sharing $B$ with $T$ and $N \le M_N$ has the same Borel torus core $H_B$. -/
theorem torusCore_eq_of_subgroupB_eq_of_subgroupN_le {T M : TitsSystem G}
    (hB : M.subgroupB = T.subgroupB) (hN : T.subgroupN ≤ M.subgroupN) :
    torusCore M = torusCore T := by
  have hMN := subgroupN_le_saturatedNormalizer_of_subgroupB_eq hB hN
  refine le_antisymm ?_ ?_
  · rw [torusCore_def M, torusCore_def T, hB]; exact le_iInf fun n ↦ iInf_le
      (fun m : M.subgroupN ↦ T.subgroupB.map (MulAut.conj (m : G)).toMonoidHom) ⟨n, hN n.2⟩
  · rw [← iInf_conj_subgroupB_saturatedNormalizer T, torusCore_def M, hB]
    exact le_iInf fun m ↦
      iInf_le (fun x : saturatedNormalizer T ↦ T.subgroupB.map (MulAut.conj (x : G)).toMonoidHom)
        ⟨m, hMN m.2⟩

/-- If $M$ shares $B$ with $T$ and $N \le M_N$, then $M$ is saturated iff $M_N = N^*$. -/
theorem isSaturated_iff_subgroupN_eq_saturatedNormalizer {T M : TitsSystem G}
    (hB : M.subgroupB = T.subgroupB) (hN : T.subgroupN ≤ M.subgroupN) :
    IsSaturated M ↔ M.subgroupN = saturatedNormalizer T := by
  rw [isSaturated_iff_torusCore_le_subgroupN (T := M),
    torusCore_eq_of_subgroupB_eq_of_subgroupN_le hB hN]
  exact ⟨fun h ↦ le_antisymm (subgroupN_le_saturatedNormalizer_of_subgroupB_eq hB hN) (sup_le hN h),
    fun h ↦ h ▸ torusCore_le_saturatedNormalizer T⟩
end SaturationAndMaximality
section IsomorphismTransport
variable {G G' : Type*} [Group G] [Group G']
private lemma ker_mulEquiv_le (T : TitsSystem G) (e : G ≃* G') :
    (e : G →* G').ker ≤ T.subgroupB := fun _ hx ↦
  (e.injective (hx.trans (map_one e).symm)) ▸ T.subgroupB.one_mem

private lemma subgroupOf_map_mulEquiv (e : G ≃* G') (B N : Subgroup G) :
    (B.subgroupOf N).map (e.subgroupMap N : N →* N.map (e : G →* G')) =
      (B.map (e : G →* G')).subgroupOf (N.map (e : G →* G')) := by
  ext ⟨y, hyN⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.ext_iff]
  exact ⟨fun ⟨⟨x, _⟩, hxB, hxy⟩ ↦ ⟨x, hxB, hxy⟩, fun ⟨x, hxB, hxy⟩ ↦
    let ⟨_, hx'N, hx'y⟩ := hyN; ⟨⟨x, e.injective (hxy.trans hx'y.symm) ▸ hx'N⟩, hxB, hxy⟩⟩

private instance intersection_map_mulEquiv_normal (T : TitsSystem G) (e : G ≃* G') :
    ((T.subgroupB.map (e : G →* G')).subgroupOf (T.subgroupN.map (e : G →* G'))).Normal :=
  map_intersection_normal T (ker_mulEquiv_le T e)

private def congrWeylEquivAux (T : TitsSystem G) (e : G ≃* G') :
    T.WeylGroup ≃* (T.subgroupN.map (e : G →* G')) ⧸
      (T.subgroupB.map (e : G →* G')).subgroupOf (T.subgroupN.map (e : G →* G')) :=
  QuotientGroup.congr T.intersection _ (e.subgroupMap T.subgroupN)
    (subgroupOf_map_mulEquiv e T.subgroupB T.subgroupN)

/-- **Transport of a Tits system along a group isomorphism** $e : G \simeq^* G'$. -/
def congr (T : TitsSystem G) (e : G ≃* G') : TitsSystem G' :=
  have hax := map_simple_axioms T (e : G →* G') (ker_mulEquiv_le T e) (congrWeylEquivAux T e)
    fun _ ↦ rfl
  { subgroupB := T.subgroupB.map (e : G →* G')
    subgroupN := T.subgroupN.map (e : G →* G')
    closure_subgroupB_union_subgroupN := map_closure_union_eq_top T e.surjective
    intersection_normal := inferInstance
    simple := (congrWeylEquivAux T e : T.WeylGroup →* _) '' T.simple
    closure_simple :=
      map_closure_eq_top_of_surjective T.closure_simple (congrWeylEquivAux T e).surjective
    exists_simpleRep_mul_self_mem := hax.1
    mul_doubleCoset_subset := hax.2.1
    exists_conj_not_mem := hax.2.2 }

/-- The Borel subgroup of `congr T e` is the image of `T.subgroupB` under $e$. -/
@[simp] theorem congr_subgroupB (T : TitsSystem G) (e : G ≃* G') :
    (congr T e).subgroupB = T.subgroupB.map (e : G →* G') := by rw [congr]

/-- The normalizer subgroup of `congr T e` is the image of `T.subgroupN` under $e$. -/
@[simp] theorem congr_subgroupN (T : TitsSystem G) (e : G ≃* G') :
    (congr T e).subgroupN = T.subgroupN.map (e : G →* G') := by rw [congr]

/-- Canonical Weyl isomorphism $\bar{e} : W \xrightarrow{\sim} W'$ induced by $e$. -/
def congrWeylEquiv (T : TitsSystem G) (e : G ≃* G') :
    T.WeylGroup ≃* (congr T e).WeylGroup := congrWeylEquivAux T e

/-- `congrWeylEquiv T e` sends the Weyl class of $n \in N$ to the Weyl class of $e(n)$. -/
@[simp] theorem congrWeylEquiv_mk (T : TitsSystem G) (e : G ≃* G') (n : T.subgroupN) :
    congrWeylEquiv T e (QuotientGroup.mk n) =
      QuotientGroup.mk ⟨e n, by rw [congr_subgroupN]; exact ⟨n, n.2, rfl⟩⟩ := (rfl)

/-- `(congrWeylEquiv T e).symm` sends the Weyl class of $n' \in e(N)$ to the Weyl class of
$e^{-1}(n')$. -/
@[simp] theorem congrWeylEquiv_symm_mk (T : TitsSystem G) (e : G ≃* G')
    (n' : (congr T e).subgroupN) :
    (congrWeylEquiv T e).symm (QuotientGroup.mk n') =
      QuotientGroup.mk ((e.subgroupMap T.subgroupN).symm ⟨n',
        by simpa only [congr_subgroupN] using n'.2⟩) := (rfl)

/-- The simple reflections of `congr T e` are the image of `T.simple` under
`congrWeylEquiv T e`. -/
@[simp] theorem congr_simple (T : TitsSystem G) (e : G ≃* G') :
    (congr T e).simple = congrWeylEquiv T e '' T.simple := (rfl)

/-- Bruhat cells transport by direct image along $e : G \simeq^* G'$. -/
@[simp] theorem congr_bruhatCell (T : TitsSystem G) (e : G ≃* G') (w : T.WeylGroup) :
    (congr T e).bruhatCell (congrWeylEquiv T e w) = e '' T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [congrWeylEquiv_mk, (congr T e).bruhatCell_mk, T.bruhatCell_mk, congr_subgroupB]
  exact (image_doubleCoset_hom (e : G →* G') T.subgroupB n).symm

/-- The torus subgroup of `congr T e` is the image of `torusSubgroup T` under $e$. -/
@[simp] theorem torusSubgroup_congr (T : TitsSystem G) (e : G ≃* G') :
    torusSubgroup (congr T e) = (torusSubgroup T).map (e : G →* G') := by
  ext y
  rw [mem_torusSubgroup_iff, congr_subgroupB, congr_subgroupN,
    Subgroup.mem_map, Subgroup.mem_map, Subgroup.mem_map]
  exact ⟨fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦
      ⟨a, mem_torusSubgroup_iff.mpr
        ⟨ha, e.injective (hae.trans hbe.symm) ▸ hb⟩, hae⟩,
    fun ⟨a, ha, hae⟩ ↦
      ⟨⟨a, (mem_torusSubgroup_iff.mp ha).1, hae⟩,
        ⟨a, (mem_torusSubgroup_iff.mp ha).2, hae⟩⟩⟩

/-- The Borel torus core of `congr T e` is the image of `torusCore T` under $e$. -/
@[simp] theorem torusCore_congr (T : TitsSystem G) (e : G ≃* G') :
    torusCore (congr T e) = (torusCore T).map (e : G →* G') := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; rw [mem_torusCore_iff, Subgroup.mem_map]
  have hmem : (∃ a ∈ torusCore T, (e : G →* G') a = e x) ↔ x ∈ torusCore T :=
    ⟨fun ⟨a, ha, hae⟩ ↦ e.injective hae ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [hmem, mem_torusCore_iff]; refine ⟨fun h n ↦ ?_, fun h n' ↦ ?_⟩
  · have hn' := h ⟨e n, by rw [congr_subgroupN]; exact ⟨n, n.2, rfl⟩⟩
    rw [congr_subgroupB] at hn'; obtain ⟨b, hb, hbe⟩ := Subgroup.mem_map.mp hn'
    exact (e.injective (by
      change e ((n : G)⁻¹ * x * n) = (e : G →* G') b; rw [map_mul, map_mul, map_inv, hbe]) :
      (n : G)⁻¹ * x * n = b) ▸ hb
  · obtain ⟨n, hn, hne⟩ := Subgroup.mem_map.mp (by simpa only [congr_subgroupN] using n'.2)
    rw [congr_subgroupB]; refine ⟨(n : G)⁻¹ * x * n, h ⟨n, hn⟩, ?_⟩
    change e (n⁻¹ * x * n) = (n' : G')⁻¹ * e x * n'; rw [map_mul, map_mul, map_inv]
    change ((e : G →* G') n)⁻¹ * e x * (e : G →* G') n = _; rw [hne]

/-- Transport along a group isomorphism preserves and reflects saturation. -/
@[simp] theorem isSaturated_congr_iff (T : TitsSystem G) (e : G ≃* G') :
    IsSaturated (congr T e) ↔ IsSaturated T := by
  rw [isSaturated_iff, isSaturated_iff, torusSubgroup_congr, torusCore_congr]
  exact ⟨fun h ↦ Subgroup.map_injective e.injective h, congrArg (Subgroup.map (e : G →* G'))⟩
end IsomorphismTransport
section NormalCoreQuotient
variable {G : Type*} [Group G]
/-- For $K \trianglelefteq G$, $K \le B$ is equivalent to $K \le \mathrm{core}_G(B)$. -/
theorem le_subgroupB_iff_le_normalCore_of_normal (T : TitsSystem G) (K : Subgroup G) [K.Normal] :
    K ≤ T.subgroupB ↔ K ≤ T.subgroupB.normalCore := Subgroup.normal_le_normalCore.symm

private lemma ker_mk_le_subgroupB {T : TitsSystem G} {K : Subgroup G} [K.Normal]
    (hKB : K ≤ T.subgroupB) : (QuotientGroup.mk' K).ker ≤ T.subgroupB :=
  (QuotientGroup.ker_mk' K).le.trans hKB

/-- When $K \trianglelefteq G$ satisfies $K \le B$, $\pi^{-1}(\pi(B)) = B$. -/
theorem comap_map_mk_subgroupB (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    (T.subgroupB.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = T.subgroupB :=
  comap_map_eq_self_of_ker_le (ker_mk_le_subgroupB hKB)

private def quotientWeylHom (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
    T.WeylGroup →* (T.subgroupN.map (QuotientGroup.mk' K)) ⧸
      (T.subgroupB.map (QuotientGroup.mk' K)).subgroupOf (T.subgroupN.map (QuotientGroup.mk' K)) :=
  let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
  QuotientGroup.map T.intersection _ ((QuotientGroup.mk' K).subgroupMap T.subgroupN)
    (comap_map_intersection_eq T (ker_mk_le_subgroupB hKB)).ge

private lemma quotientWeylHom_bijective (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
    Function.Bijective (quotientWeylHom T K hKB) := by
  let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
  refine ⟨by rw [quotientWeylHom]
             exact quotientGroup_map_injective _ _ _ _
               (comap_map_intersection_eq T (ker_mk_le_subgroupB hKB)).le, ?_⟩
  rw [quotientWeylHom]; exact QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp ((QuotientGroup.mk' K).subgroupMap_surjective T.subgroupN)) _

private lemma preimage_doubleCoset_mk (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) (g : G) :
    QuotientGroup.mk' K ⁻¹'
      DoubleCoset.doubleCoset (QuotientGroup.mk' K g)
        (T.subgroupB.map (QuotientGroup.mk' K)) (T.subgroupB.map (QuotientGroup.mk' K)) =
      DoubleCoset.doubleCoset g T.subgroupB T.subgroupB := by
  ext x; rw [Set.mem_preimage, ← image_doubleCoset_hom (QuotientGroup.mk' K)]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hker : z⁻¹ * x ∈ K := QuotientGroup.ker_mk' K ▸
    MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hzx, inv_mul_cancel])
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
  exact DoubleCoset.mem_doubleCoset.mpr ⟨b₁, hb₁, b₂ * ((b₁ * g * b₂)⁻¹ * x),
    T.subgroupB.mul_mem hb₂ (hKB hker), by group⟩

/-- **Quotient Tits system** in $G / K$ modulo $K \trianglelefteq G$ with $K \le B$. -/
noncomputable def quotient (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) : TitsSystem (G ⧸ K) :=
  let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
  have hax := map_simple_axioms T (QuotientGroup.mk' K) (ker_mk_le_subgroupB hKB)
    (quotientWeylHom T K hKB) fun _ ↦ rfl
  { subgroupB := T.subgroupB.map (QuotientGroup.mk' K)
    subgroupN := T.subgroupN.map (QuotientGroup.mk' K)
    closure_subgroupB_union_subgroupN :=
      map_closure_union_eq_top T (QuotientGroup.mk'_surjective K)
    intersection_normal := inferInstance
    simple := quotientWeylHom T K hKB '' T.simple
    closure_simple :=
      map_closure_eq_top_of_surjective T.closure_simple (quotientWeylHom_bijective T K hKB).2
    exists_simpleRep_mul_self_mem := hax.1
    mul_doubleCoset_subset := hax.2.1
    exists_conj_not_mem := hax.2.2 }

/-- The Borel subgroup of `quotient T K hKB` is the image of `T.subgroupB` in $G / K$. -/
@[simp] theorem quotient_subgroupB (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    (quotient T K hKB).subgroupB = T.subgroupB.map (QuotientGroup.mk' K) := by rw [quotient]

/-- The normalizer subgroup of `quotient T K hKB` is the image of `T.subgroupN` in $G / K$. -/
@[simp] theorem quotient_subgroupN (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    (quotient T K hKB).subgroupN = T.subgroupN.map (QuotientGroup.mk' K) := by rw [quotient]

/-- Canonical Weyl isomorphism $\Psi_K : W \xrightarrow{\sim} \bar{N} / (\bar{B} \cap \bar{N})$. -/
noncomputable def quotientWeylEquiv (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) : T.WeylGroup ≃* (quotient T K hKB).WeylGroup :=
  let _ := map_intersection_normal T (ker_mk_le_subgroupB hKB)
  MulEquiv.ofBijective (quotientWeylHom T K hKB) (quotientWeylHom_bijective T K hKB)

/-- `quotientWeylEquiv T K hKB` sends the Weyl class of $n \in N$ to the Weyl class of
$n K \in \bar{N}$. -/
@[simp] theorem quotientWeylEquiv_mk (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) (n : T.subgroupN) :
    quotientWeylEquiv T K hKB (QuotientGroup.mk n) =
      QuotientGroup.mk ⟨(n : G ⧸ K), by rw [quotient_subgroupN]; exact ⟨n, n.2, rfl⟩⟩ :=
  (rfl)

/-- `(quotientWeylEquiv T K hKB).symm` sends the Weyl class of $n K \in \bar{N}$ ($n \in N$) back
to the Weyl class of $n$. -/
@[simp] theorem quotientWeylEquiv_symm_mk (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) (n : T.subgroupN) :
    (quotientWeylEquiv T K hKB).symm
      (QuotientGroup.mk ⟨(n : G ⧸ K), by rw [quotient_subgroupN]; exact ⟨n, n.2, rfl⟩⟩) =
      QuotientGroup.mk n := by
  rw [← quotientWeylEquiv_mk T K hKB n, MulEquiv.symm_apply_apply]

/-- The simple reflections of `quotient T K hKB` are the image of `T.simple` under
`quotientWeylEquiv T K hKB`. -/
@[simp] theorem quotient_simple (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) :
    (quotient T K hKB).simple = quotientWeylEquiv T K hKB '' T.simple := (rfl)

/-- Image identity for quotient Bruhat cells: $\bar{C}(\Psi_K(w)) = \pi(C(w))$. -/
@[simp] theorem quotient_bruhatCell (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) (w : T.WeylGroup) :
    (quotient T K hKB).bruhatCell (quotientWeylEquiv T K hKB w) =
      QuotientGroup.mk' K '' T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [quotientWeylEquiv_mk, (quotient T K hKB).bruhatCell_mk, T.bruhatCell_mk, quotient_subgroupB]
  exact (image_doubleCoset_hom (QuotientGroup.mk' K) T.subgroupB n).symm

/-- Preimage identity for quotient Bruhat cells: $\pi^{-1}(\bar{C}(\Psi_K(w))) = C(w)$. -/
theorem preimage_quotient_bruhatCell (T : TitsSystem G) (K : Subgroup G) [K.Normal]
    (hKB : K ≤ T.subgroupB) (w : T.WeylGroup) :
    QuotientGroup.mk' K ⁻¹' (quotient T K hKB).bruhatCell (quotientWeylEquiv T K hKB w) =
      T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [quotient_bruhatCell, T.bruhatCell_mk, image_doubleCoset_hom, preimage_doubleCoset_mk T K hKB]
end NormalCoreQuotient
section DirectProduct
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
private lemma prod_intersection_map_prodEquiv (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    ((T₁.subgroupB.prod T₂.subgroupB).subgroupOf (T₁.subgroupN.prod T₂.subgroupN)).map
      (T₁.subgroupN.prodEquiv T₂.subgroupN :
        T₁.subgroupN.prod T₂.subgroupN →* T₁.subgroupN × T₂.subgroupN) =
      T₁.intersection.prod T₂.intersection := by
  ext ⟨n₁, n₂⟩; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_prod]
  refine ⟨fun ⟨⟨⟨a₁, a₂⟩, _⟩, haB, heq⟩ ↦ ?_, fun ⟨hn₁, hn₂⟩ ↦ ⟨⟨(n₁, n₂), ⟨n₁.2, n₂.2⟩⟩,
    ⟨hn₁, hn₂⟩, rfl⟩⟩
  have h1 : a₁ = n₁ := congrArg (Subgroup.subtype T₁.subgroupN ∘ Prod.fst) heq
  have h2 : a₂ = n₂ := congrArg (Subgroup.subtype T₂.subgroupN ∘ Prod.snd) heq
  exact ⟨h1 ▸ haB.1, h2 ▸ haB.2⟩

private instance prod_intersection_normal (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    ((T₁.subgroupB.prod T₂.subgroupB).subgroupOf (T₁.subgroupN.prod T₂.subgroupN)).Normal := by
  have heq : (T₁.subgroupB.prod T₂.subgroupB).subgroupOf (T₁.subgroupN.prod T₂.subgroupN) =
      (T₁.intersection.prod T₂.intersection).comap
        (T₁.subgroupN.prodEquiv T₂.subgroupN :
          T₁.subgroupN.prod T₂.subgroupN →* T₁.subgroupN × T₂.subgroupN) := by
    rw [← prod_intersection_map_prodEquiv T₁ T₂,
      Subgroup.comap_map_eq_self_of_injective (T₁.subgroupN.prodEquiv T₂.subgroupN).injective]
  rw [heq]; exact Subgroup.Normal.comap inferInstance _

private def prodWeylEquivAux (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    (T₁.subgroupN.prod T₂.subgroupN) ⧸
      (T₁.subgroupB.prod T₂.subgroupB).subgroupOf (T₁.subgroupN.prod T₂.subgroupN) ≃*
    T₁.WeylGroup × T₂.WeylGroup :=
  (QuotientGroup.congr _ _ (T₁.subgroupN.prodEquiv T₂.subgroupN)
    (prod_intersection_map_prodEquiv T₁ T₂)).trans
    (QuotientGroup.prodMulEquiv T₁.intersection T₂.intersection)

private lemma doubleCoset_prod_eq (B₁ : Subgroup G₁) (B₂ : Subgroup G₂) (g₁ : G₁) (g₂ : G₂) :
    DoubleCoset.doubleCoset (g₁, g₂) (B₁.prod B₂) (B₁.prod B₂) =
      (DoubleCoset.doubleCoset g₁ B₁ B₁) ×ˢ (DoubleCoset.doubleCoset g₂ B₂ B₂) := by
  ext ⟨x₁, x₂⟩; simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe, Subgroup.mem_prod,
    Set.mem_prod, Prod.mul_def, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, h₁, h₂⟩ ↦
      ⟨⟨a₁, ha₁, b₁, hb₁, h₁⟩, ⟨a₂, ha₂, b₂, hb₂, h₂⟩⟩,
    fun ⟨⟨a₁, ha₁, b₁, hb₁, h₁⟩, ⟨a₂, ha₂, b₂, hb₂, h₂⟩⟩ ↦
      ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, h₁, h₂⟩⟩

private lemma mul_mem_doubleCoset_self_left {H : Type*} [Group H] {B : Subgroup H} {x y g : H}
    (hx : x ∈ B) (hy : y ∈ DoubleCoset.doubleCoset g B B) :
    x * y ∈ DoubleCoset.doubleCoset g B B := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  exact DoubleCoset.mem_doubleCoset.mpr ⟨x * b₁, mul_mem hx hb₁, b₂, hb₂, by group⟩

/-- **Binary direct product of Tits systems** on $G_1 \times G_2$. -/
def prod (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) : TitsSystem (G₁ × G₂) where
  subgroupB := T₁.subgroupB.prod T₂.subgroupB
  subgroupN := T₁.subgroupN.prod T₂.subgroupN
  closure_subgroupB_union_subgroupN :=
    closure_inl_inr_eq_top T₁.closure_subgroupB_union_subgroupN T₂.closure_subgroupB_union_subgroupN
      (by rintro _ ⟨x, hx | hx, rfl⟩; exacts [Or.inl ⟨hx, one_mem _⟩, Or.inr ⟨hx, one_mem _⟩])
      (by rintro _ ⟨y, hy | hy, rfl⟩; exacts [Or.inl ⟨one_mem _, hy⟩, Or.inr ⟨one_mem _, hy⟩])
  intersection_normal := prod_intersection_normal T₁ T₂
  simple := prodWeylEquivAux T₁ T₂ ⁻¹'
    ((T₁.simple ×ˢ ({1} : Set T₂.WeylGroup)) ∪ (({1} : Set T₁.WeylGroup) ×ˢ T₂.simple))
  closure_simple := by
    dsimp only
    have hpre : prodWeylEquivAux T₁ T₂ ⁻¹'
        ((T₁.simple ×ˢ ({1} : Set T₂.WeylGroup)) ∪ (({1} : Set T₁.WeylGroup) ×ˢ T₂.simple)) =
        (prodWeylEquivAux T₁ T₂).symm.toMonoidHom ''
          ((T₁.simple ×ˢ ({1} : Set T₂.WeylGroup)) ∪ (({1} : Set T₁.WeylGroup) ×ˢ T₂.simple)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, MulEquiv.coe_toMonoidHom]
      exact ⟨fun hx ↦ ⟨prodWeylEquivAux T₁ T₂ x, hx, (prodWeylEquivAux T₁ T₂).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ((prodWeylEquivAux T₁ T₂).apply_symm_apply y).symm ▸ hy⟩
    rw [hpre]; refine map_closure_eq_top_of_surjective ?_ (prodWeylEquivAux T₁ T₂).symm.surjective
    exact closure_inl_inr_eq_top T₁.closure_simple T₂.closure_simple
      (by rintro _ ⟨s, hs, rfl⟩; exact Or.inl ⟨hs, rfl⟩)
      (by rintro _ ⟨s, hs, rfl⟩; exact Or.inr ⟨rfl, hs⟩)
  exists_simpleRep_mul_self_mem _ hs := by
    rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
    · obtain ⟨r₁, hr₁, hsq₁⟩ := T₁.exists_simpleRep_mul_self_mem _ hs₁
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(r₁, 1), ⟨r₁.2, one_mem _⟩⟩
      exact ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hr₁ hs₂.symm),
        ⟨hsq₁, by change (1 : G₂) * 1 ∈ T₂.subgroupB; rw [mul_one]; exact one_mem _⟩⟩
    · obtain ⟨r₂, hr₂, hsq₂⟩ := T₂.exists_simpleRep_mul_self_mem _ hs₂
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(1, r₂), ⟨one_mem _, r₂.2⟩⟩
      exact ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hs₁.symm hr₂),
        ⟨by change (1 : G₁) * 1 ∈ T₁.subgroupB; rw [mul_one]; exact one_mem _, hsq₂⟩⟩
  mul_doubleCoset_subset _ hs := by
    rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
    · obtain ⟨r₁, hr₁, hmul₁⟩ := T₁.mul_doubleCoset_subset _ hs₁
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(r₁, 1), ⟨r₁.2, one_mem _⟩⟩
      refine ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hr₁ hs₂.symm), fun w ↦ ?_⟩
      change DoubleCoset.doubleCoset ((r₁ : G₁), (1 : G₂)) _ _ *
          DoubleCoset.doubleCoset (w.1.1, w.1.2) _ _ ⊆
        DoubleCoset.doubleCoset ((r₁ : G₁) * w.1.1, 1 * w.1.2) _ _ ∪
          DoubleCoset.doubleCoset (w.1.1, w.1.2) _ _
      rw [one_mul, doubleCoset_prod_eq, doubleCoset_prod_eq, doubleCoset_prod_eq,
        doubleCoset_one_self]
      rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, ⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩
      exact (hmul₁ ⟨w.1.1, w.2.1⟩ (Set.mul_mem_mul hx₁ hy₁)).imp
        (⟨·, mul_mem_doubleCoset_self_left hx₂ hy₂⟩) (⟨·, mul_mem_doubleCoset_self_left hx₂ hy₂⟩)
    · obtain ⟨r₂, hr₂, hmul₂⟩ := T₂.mul_doubleCoset_subset _ hs₂
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(1, r₂), ⟨one_mem _, r₂.2⟩⟩
      refine ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hs₁.symm hr₂), fun w ↦ ?_⟩
      change DoubleCoset.doubleCoset ((1 : G₁), (r₂ : G₂)) _ _ *
          DoubleCoset.doubleCoset (w.1.1, w.1.2) _ _ ⊆
        DoubleCoset.doubleCoset (1 * w.1.1, (r₂ : G₂) * w.1.2) _ _ ∪
          DoubleCoset.doubleCoset (w.1.1, w.1.2) _ _
      rw [one_mul, doubleCoset_prod_eq, doubleCoset_prod_eq, doubleCoset_prod_eq,
        doubleCoset_one_self]
      rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, ⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩
      exact (hmul₂ ⟨w.1.2, w.2.2⟩ (Set.mul_mem_mul hx₂ hy₂)).imp
        (⟨mul_mem_doubleCoset_self_left hx₁ hy₁, ·⟩) (⟨mul_mem_doubleCoset_self_left hx₁ hy₁, ·⟩)
  exists_conj_not_mem _ hs := by
    rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
    · obtain ⟨r₁, hr₁, b₁, hb₁⟩ := T₁.exists_conj_not_mem _ hs₁
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(r₁, 1), ⟨r₁.2, one_mem _⟩⟩
      exact ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hr₁ hs₂.symm),
        ⟨(b₁, 1), ⟨b₁.2, one_mem _⟩⟩, fun hmem ↦ hb₁ hmem.1⟩
    · obtain ⟨r₂, hr₂, b₂, hb₂⟩ := T₂.exists_conj_not_mem _ hs₂
      let r : T₁.subgroupN.prod T₂.subgroupN := ⟨(1, r₂), ⟨one_mem _, r₂.2⟩⟩
      exact ⟨r, (prodWeylEquivAux T₁ T₂).injective (Prod.ext hs₁.symm hr₂),
        ⟨(1, b₂), ⟨one_mem _, b₂.2⟩⟩, fun hmem ↦ hb₂ hmem.2⟩

/-- The Borel subgroup of `prod T₁ T₂` is the direct product `T₁.subgroupB.prod T₂.subgroupB`. -/
@[simp] theorem prod_subgroupB (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    (prod T₁ T₂).subgroupB = T₁.subgroupB.prod T₂.subgroupB := by rw [prod]

/-- The normalizer subgroup of `prod T₁ T₂` is `T₁.subgroupN.prod T₂.subgroupN`. -/
@[simp] theorem prod_subgroupN (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    (prod T₁ T₂).subgroupN = T₁.subgroupN.prod T₂.subgroupN := by rw [prod]

/-- Canonical Weyl isomorphism $\Theta : W(T_1 \times T_2) \xrightarrow{\sim} W_1 \times W_2$. -/
def prodWeylEquiv (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    (prod T₁ T₂).WeylGroup ≃* T₁.WeylGroup × T₂.WeylGroup := prodWeylEquivAux T₁ T₂

/-- `prodWeylEquiv T₁ T₂` sends the Weyl class of $n \in N_1 \times N_2$ to the pair of coordinate
Weyl classes. -/
@[simp] theorem prodWeylEquiv_mk (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂)
    (n : (prod T₁ T₂).subgroupN) :
    prodWeylEquiv T₁ T₂ (QuotientGroup.mk n) =
      (QuotientGroup.mk ⟨n.1.1, ((prod_subgroupN T₁ T₂ ▸ n.2 :
          (n : G₁ × G₂) ∈ T₁.subgroupN.prod T₂.subgroupN)).1⟩,
        QuotientGroup.mk ⟨n.1.2, ((prod_subgroupN T₁ T₂ ▸ n.2 :
          (n : G₁ × G₂) ∈ T₁.subgroupN.prod T₂.subgroupN)).2⟩) := (rfl)

/-- `(prodWeylEquiv T₁ T₂).symm` sends a pair of Weyl classes of $n_1 \in N_1$ and $n_2 \in N_2$
to the Weyl class of $(n_1, n_2)$. -/
@[simp] theorem prodWeylEquiv_symm_mk (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂)
    (n₁ : T₁.subgroupN) (n₂ : T₂.subgroupN) :
    (prodWeylEquiv T₁ T₂).symm (QuotientGroup.mk n₁, QuotientGroup.mk n₂) =
      QuotientGroup.mk ⟨(n₁, n₂), by rw [prod_subgroupN]; exact ⟨n₁.2, n₂.2⟩⟩ := (rfl)

/-- The simple reflections of `prod T₁ T₂` are the preimage of
$(S_1 \times \{1\}) \cup (\{1\} \times S_2)$ under `prodWeylEquiv T₁ T₂`. -/
@[simp] theorem prod_simple (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    (prod T₁ T₂).simple = prodWeylEquiv T₁ T₂ ⁻¹'
      ((T₁.simple ×ˢ ({1} : Set T₂.WeylGroup)) ∪ (({1} : Set T₁.WeylGroup) ×ˢ T₂.simple)) := (rfl)

/-- Product Bruhat cells satisfy $C(\Theta^{-1}(w_1, w_2)) = C_1(w_1) \times C_2(w_2)$. -/
@[simp] theorem prod_bruhatCell (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂)
    (w₁ : T₁.WeylGroup) (w₂ : T₂.WeylGroup) :
    (prod T₁ T₂).bruhatCell ((prodWeylEquiv T₁ T₂).symm (w₁, w₂)) =
      T₁.bruhatCell w₁ ×ˢ T₂.bruhatCell w₂ := by
  obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective w₁
  obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective w₂
  rw [prodWeylEquiv_symm_mk, (prod T₁ T₂).bruhatCell_mk, T₁.bruhatCell_mk, T₂.bruhatCell_mk,
    prod_subgroupB]; exact doubleCoset_prod_eq T₁.subgroupB T₂.subgroupB n₁ n₂

/-- The torus subgroup of `prod T₁ T₂` is the direct product of the factor torus subgroups. -/
@[simp] theorem torusSubgroup_prod (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    torusSubgroup (prod T₁ T₂) = (torusSubgroup T₁).prod (torusSubgroup T₂) := by
  ext ⟨g₁, g₂⟩
  simp only [mem_torusSubgroup_iff, prod_subgroupB, prod_subgroupN,
    Subgroup.mem_prod]; tauto

/-- The Borel torus core of a direct product Tits system is $H_{B_1} \times H_{B_2}$. -/
@[simp] theorem torusCore_prod (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    torusCore (prod T₁ T₂) = (torusCore T₁).prod (torusCore T₂) := by
  ext ⟨g₁, g₂⟩; rw [mem_torusCore_iff, Subgroup.mem_prod, mem_torusCore_iff, mem_torusCore_iff]
  refine ⟨fun h ↦ ⟨fun n₁ ↦ ?_, fun n₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ n ↦ ?_⟩
  · have hn := h ⟨(n₁, 1), by rw [prod_subgroupN]; exact ⟨n₁.2, one_mem _⟩⟩
    rw [prod_subgroupB] at hn; exact hn.1
  · have hn := h ⟨(1, n₂), by rw [prod_subgroupN]; exact ⟨one_mem _, n₂.2⟩⟩
    rw [prod_subgroupB] at hn; exact hn.2
  · have hn_mem : (n : G₁ × G₂) ∈ T₁.subgroupN.prod T₂.subgroupN := by
      simpa only [prod_subgroupN] using n.2
    rw [prod_subgroupB]; exact ⟨h₁ ⟨n.1.1, hn_mem.1⟩, h₂ ⟨n.1.2, hn_mem.2⟩⟩

/-- A binary direct product Tits system is saturated iff both factors are saturated. -/
@[simp] theorem isSaturated_prod_iff (T₁ : TitsSystem G₁) (T₂ : TitsSystem G₂) :
    IsSaturated (prod T₁ T₂) ↔ IsSaturated T₁ ∧ IsSaturated T₂ := by
  rw [isSaturated_iff, isSaturated_iff, isSaturated_iff, torusSubgroup_prod, torusCore_prod]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · ext x₁; simpa only [Subgroup.mem_prod, one_mem, and_true] using SetLike.ext_iff.mp h (x₁, 1)
  · ext x₂; simpa only [Subgroup.mem_prod, one_mem, true_and] using SetLike.ext_iff.mp h (1, x₂)
end DirectProduct
end PaperLib.TitsSystem

namespace PaperLib
open Matrix TauCeti
section LinearWitnesses
section SwapSubgroup
variable (k : Type*) [Field k]
private def glTwoSwapSubgroup : Subgroup (GL (Fin 2) k) :=
  Subgroup.zpowers (permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1))

private lemma mem_glTwoSwapSubgroup_iff {g : GL (Fin 2) k} :
    g ∈ glTwoSwapSubgroup k ↔
      g = 1 ∨ g = permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1) := by
  set w₀ : GL (Fin 2) k := permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1)
  have hsq : w₀ ^ 2 = 1 := by rw [sq, ← map_mul, Equiv.swap_mul_self, map_one]
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.elim (· ▸ one_mem _) (· ▸ Subgroup.mem_zpowers _)⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
  · left; change w₀ ^ (2 * q) = 1; rw [_root_.zpow_mul, zpow_two, ← sq, hsq, _root_.one_zpow]
  · right; change w₀ ^ (2 * q + 1) = w₀
    rw [_root_.zpow_add, zpow_one, _root_.zpow_mul, zpow_two, ← sq, hsq, _root_.one_zpow, one_mul]

private lemma upperTriangularGroup_inf_glTwoSwapSubgroup_eq_bot :
    upperTriangularGroup (Fin 2) k ⊓ glTwoSwapSubgroup k = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgB, hgN⟩; rw [Subgroup.mem_bot]
  rcases (mem_glTwoSwapSubgroup_iff k).mp hgN with rfl | rfl
  · rfl
  · rw [← gl2WeylElement_eq_permutationGL_swap] at hgB
    exact (gl2WeylElement_notMem_gl2Borel hgB).elim

private instance upperTriangularGroup_subgroupOf_glTwoSwapSubgroup_normal :
    ((upperTriangularGroup (Fin 2) k).subgroupOf (glTwoSwapSubgroup k)).Normal := by
  have hbot : (upperTriangularGroup (Fin 2) k).subgroupOf (glTwoSwapSubgroup k) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext ?_)
    have hmem : (x : GL (Fin 2) k) ∈ upperTriangularGroup (Fin 2) k ⊓ glTwoSwapSubgroup k :=
      ⟨hx, x.2⟩
    rwa [upperTriangularGroup_inf_glTwoSwapSubgroup_eq_bot, Subgroup.mem_bot] at hmem
  rw [hbot]; infer_instance

/-- Unsaturated rank-one Tits system on $\mathrm{GL}_2(k)$ with normalizer $\langle w_0 \rangle$. -/
noncomputable def glTwoSwapTitsSystem : TitsSystem (GL (Fin 2) k) :=
  TauCeti.TitsSystem.ofRankOne (upperTriangularGroup (Fin 2) k) (glTwoSwapSubgroup k)
    ⟨permutationGL (k := k) (Equiv.swap 0 1), Subgroup.mem_zpowers _⟩
    (by dsimp only; rw [← map_mul, Equiv.swap_mul_self, map_one]; exact one_mem _)
    (fun x hx ↦ ((mem_glTwoSwapSubgroup_iff k).mp hx).imp (fun h ↦ by rw [h]; exact one_mem _)
      fun h ↦ by dsimp only; rw [h, inv_mul_cancel]; exact one_mem _)
    ⟨transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : k),
      transvectionUnit_mem_upperTriangularGroup (show (0 : Fin 2) < 1 by decide) (1 : k), by
        dsimp only; intro hmem
        have hconj : permutationGL (k := k) (Equiv.swap 0 1) *
            transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : k) *
            (permutationGL (k := k) (Equiv.swap 0 1))⁻¹ =
            (permutationGL (k := k) (Equiv.swap 0 1))⁻¹ *
              transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : k) *
              permutationGL (k := k) (Equiv.swap 0 1) := by rw [← map_inv, Equiv.swap_inv]
        have hentry := UpperTriangularGroup.mem_iff.mp hmem (i := 1) (j := 0) (by decide)
        rw [hconj, coe_permutationGL_inv_mul_mul_permutationGL_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, coe_transvectionUnit, Matrix.transvection] at hentry
        simp at hentry⟩
    (fun g ↦ (em (g ∈ GL2Borel k)).imp id fun hg ↦ by
      dsimp only; rw [← gl2WeylElement_eq_permutationGL_swap]
      exact GL2Borel.mem_doubleCoset_weyl_of_notMem hg)

/-- The Borel subgroup of `PaperLib.glTwoSwapTitsSystem k` is `upperTriangularGroup (Fin 2) k`. -/
@[simp] theorem glTwoSwapTitsSystem_subgroupB :
    (glTwoSwapTitsSystem k).subgroupB = upperTriangularGroup (Fin 2) k := by
  rw [glTwoSwapTitsSystem, TauCeti.TitsSystem.ofRankOne_subgroupB]

/-- The normalizer subgroup of `PaperLib.glTwoSwapTitsSystem k` is the subgroup generated by the
swap permutation matrix. -/
@[simp] theorem glTwoSwapTitsSystem_subgroupN :
    (glTwoSwapTitsSystem k).subgroupN =
      Subgroup.zpowers (permutationGL (k := k) (Equiv.swap 0 1)) := by
  rw [glTwoSwapTitsSystem, TauCeti.TitsSystem.ofRankOne_subgroupN]; rfl

/-- The simple reflection set of `PaperLib.glTwoSwapTitsSystem k` is the singleton of the swap
matrix class. -/
@[simp] theorem glTwoSwapTitsSystem_simple :
    (glTwoSwapTitsSystem k).simple =
      {QuotientGroup.mk ⟨permutationGL (k := k) (Equiv.swap 0 1),
        by rw [glTwoSwapTitsSystem_subgroupN]; exact Subgroup.mem_zpowers _⟩} :=
  TauCeti.TitsSystem.ofRankOne_simple

/-- The torus subgroup $B \cap N_0$ of `glTwoSwapTitsSystem` is trivial. -/
@[simp] theorem glTwoSwapTitsSystem_torusSubgroup :
    TitsSystem.torusSubgroup (glTwoSwapTitsSystem k) = ⊥ := by
  rw [TitsSystem.torusSubgroup_def, glTwoSwapTitsSystem_subgroupB,
    glTwoSwapTitsSystem_subgroupN]
  exact upperTriangularGroup_inf_glTwoSwapSubgroup_eq_bot k
end SwapSubgroup
section Field
variable (k : Type*) [Field k] [Nontrivial kˣ]
/-- The Borel torus core $H_B$ of `glTitsSystem k n` is the diagonal torus. -/
@[simp] theorem glTitsSystem_torusCore (n : ℕ) :
    TitsSystem.torusCore (glTitsSystem k n) = diagonalTorus k (n + 1) := by
  refine le_antisymm (fun g hg ↦ ?_)
    (glTitsSystem_torusSubgroup k n ▸ TitsSystem.torusSubgroup_le_torusCore (glTitsSystem k n))
  have h1 : g ∈ upperTriangularGroup (Fin (n + 1)) k := by
    simpa only [glTitsSystem_subgroupB, Subgroup.coe_one, inv_one, one_mul, mul_one] using
      TitsSystem.mem_torusCore_iff.mp hg 1
  let nrev : (glTitsSystem k n).subgroupN :=
    ⟨permutationGL (k := k) Fin.revPerm, glTitsSystem_subgroupN k n ▸
      permutationGL_mem_normalizer Fin.revPerm⟩
  have hrev : (permutationGL (k := k) Fin.revPerm)⁻¹ * g *
      permutationGL (k := k) Fin.revPerm ∈ upperTriangularGroup (Fin (n + 1)) k := by
    simpa only [glTitsSystem_subgroupB, nrev] using TitsSystem.mem_torusCore_iff.mp hg nrev
  refine mem_diagonalTorus_iff.mpr fun i j hij ↦ (lt_or_gt_of_ne hij).elim (fun hlt ↦ ?_)
    (fun hgt ↦ UpperTriangularGroup.mem_iff.mp h1 hgt)
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using
    (UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff Fin.revPerm g).mp hrev
      (Fin.rev_lt_rev.mpr hlt)

/-- `glTitsSystem k n` is saturated over every field $k$ with nontrivial unit group $k^\times$. -/
@[simp] theorem isSaturated_glTitsSystem (n : ℕ) :
    TitsSystem.IsSaturated (glTitsSystem k n) := by
  rw [TitsSystem.isSaturated_iff, glTitsSystem_torusSubgroup, glTitsSystem_torusCore]

private lemma glTwoSwapSubgroup_le_glTitsSystem_subgroupN :
    (glTwoSwapTitsSystem k).subgroupN ≤ (glTitsSystem k 1).subgroupN := by
  rw [glTwoSwapTitsSystem_subgroupN, glTitsSystem_subgroupN, Subgroup.zpowers_le]
  exact permutationGL_mem_normalizer (Equiv.swap 0 1)

/-- The Borel torus core $H_B$ of `glTwoSwapTitsSystem` is the full diagonal torus. -/
@[simp] theorem glTwoSwapTitsSystem_torusCore :
    TitsSystem.torusCore (glTwoSwapTitsSystem k) = diagonalTorus k 2 := by
  rw [← TitsSystem.torusCore_eq_of_subgroupB_eq_of_subgroupN_le
    (T := glTwoSwapTitsSystem k) (M := glTitsSystem k 1)
    (by rw [glTitsSystem_subgroupB, glTwoSwapTitsSystem_subgroupB])
    (glTwoSwapSubgroup_le_glTitsSystem_subgroupN k), glTitsSystem_torusCore]

/-- When $\lvert k^\times \rvert \ge 2$, `glTwoSwapTitsSystem k` is not saturated. -/
theorem not_isSaturated_glTwoSwapTitsSystem :
    ¬ TitsSystem.IsSaturated (glTwoSwapTitsSystem k) := by
  rw [TitsSystem.isSaturated_iff, glTwoSwapTitsSystem_torusSubgroup, glTwoSwapTitsSystem_torusCore]
  intro hbot; obtain ⟨u, v, huv⟩ := exists_pair_ne kˣ
  let d : Fin 2 → kˣ := fun i ↦ if i = 0 then u * v⁻¹ else 1
  have hd_mem : diagGL d ∈ (⊥ : Subgroup (GL (Fin 2) k)) :=
    hbot.symm ▸ mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩
  have hd_eq : d = 1 := diagGL_injective ((Subgroup.mem_bot.mp hd_mem).trans (map_one diagGL).symm)
  exact huv (mul_inv_eq_one.mp (by simpa only [d, ↓reduceIte, Pi.one_apply] using congrFun hd_eq 0))

/-- `saturatedNormalizer` of `glTwoSwapTitsSystem k` equals `(glTitsSystem k 1).subgroupN`. -/
@[simp] theorem glTwoSwapTitsSystem_saturatedNormalizer :
    TitsSystem.saturatedNormalizer (glTwoSwapTitsSystem k) = (glTitsSystem k 1).subgroupN :=
  ((TitsSystem.isSaturated_iff_subgroupN_eq_saturatedNormalizer
    (T := glTwoSwapTitsSystem k) (M := glTitsSystem k 1)
    (by rw [glTitsSystem_subgroupB, glTwoSwapTitsSystem_subgroupB])
    (glTwoSwapSubgroup_le_glTitsSystem_subgroupN k)).mp (isSaturated_glTitsSystem k 1)).symm
end Field
private instance instNontrivialRatUnits : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

/-- Nontrivial positive witness for `PaperLib.TitsSystem.IsSaturated` on
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_nontrivial_isSaturated :
    ∃ T : TitsSystem (GL (Fin 2) ℚ),
      Nontrivial (GL (Fin 2) ℚ) ∧ T.simple.Nonempty ∧ TitsSystem.IsSaturated T :=
  ⟨glTitsSystem ℚ 1, nontrivial_gl_fin_succ ℚ 1,
    by rw [glTitsSystem_simple]; exact ⟨_, ⟨0, rfl⟩⟩, isSaturated_glTitsSystem ℚ 1⟩

/-- Nontrivial negative witness for `PaperLib.TitsSystem.IsSaturated` on
$\mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_nontrivial_not_isSaturated :
    ∃ T : TitsSystem (GL (Fin 2) ℚ),
      Nontrivial (GL (Fin 2) ℚ) ∧ T.simple.Nonempty ∧ ¬ TitsSystem.IsSaturated T :=
  ⟨glTwoSwapTitsSystem ℚ, nontrivial_gl_fin_succ ℚ 1,
    by rw [glTwoSwapTitsSystem_simple]; exact Set.singleton_nonempty _,
    not_isSaturated_glTwoSwapTitsSystem ℚ⟩
end LinearWitnesses
end PaperLib
