module

public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

/-!
# Amalgamated Subgroups of Direct Products, Goursat Bijections, and Conjugacy

Amalgamated (fibered-product) subgroups of `G₁ × G₂` on `Mathlib.GroupTheory.Goursat`,
`PaperLib.GroupTheory.QuotientGroup.Subdirect`, and
`PaperLib.RepresentationTheory.BurnsideRing.OrbitType`: (1) `Subgroup.amalgamated` with
projections, Goursat kernels, conjugation transport, and the bridge to
`QuotientGroup.goursatSubgroup`; (2) Goursat 5-tuple (`Subgroup.GoursatQuotientIso`) and 4-tuple
(`Subgroup.GoursatQuotientEpi`) bijections, amalgamated existence, and quotient projection
isomorphisms; (3) automorphism-conjugation equality criterion, fiber equivalence, and cardinality
formula `|H ^φ×_L^ψ K| = |ker φ| · |L| · |ker ψ|`; (4) general and same-factor conjugacy criteria,
the `(N(H₀) ∩ N(H)) × (N(K₀) ∩ N(K)) × Aut(L)` action on `EpiWithKer H H₀ L × EpiWithKer K K₀ L`,
and orbit-type injectivity; (5) folded twisted subgroups `Subgroup.foldedTwisted K φ l`; and
(6) witnesses on `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 4)`, and a sharpness counterexample on
`Multiplicative (ZMod 3)` showing `α ∈ Aut(L)` cannot be omitted from same-factor conjugacy.

## Main declarations

- `Subgroup.amalgamated`, `Subgroup.goursatFst_amalgamated`, `Subgroup.goursatSnd_amalgamated`,
  `Subgroup.amalgamated_eq_map_goursatSubgroup`, `Subgroup.conj_smul_amalgamated`.
- `Subgroup.GoursatQuotientIso`, `Subgroup.goursatQuotientIsoEquiv`, `Subgroup.GoursatQuotientEpi`,
  `Subgroup.goursatQuotientEpiEquiv`, `Subgroup.exists_amalgamated_eq`,
  `Subgroup.GoursatQuotientIso.quotientFstEquiv`, `Subgroup.GoursatQuotientIso.quotientSndEquiv`.
- `Subgroup.amalgamated_eq_amalgamated_iff`, `Subgroup.amalgamatedFiberEquiv`,
  `Subgroup.amalgamatedEquivKerProd`, `Subgroup.natCard_amalgamated`.
- `Subgroup.isConjugate_amalgamated_iff`, `Subgroup.isConjugate_amalgamated_same_factors_iff`,
  `Subgroup.EpiWithKer`, `Subgroup.isConjugate_amalgamated_epiWithKer_iff_mem_orbit`,
  `Subgroup.epiWithKerOrbitToOrbitType`, `Subgroup.epiWithKerOrbitToOrbitType_injective`.
- `Subgroup.foldedTwisted`, `Subgroup.foldedTwisted_eq_amalgamated_range`,
  `Subgroup.natCard_foldedTwisted_of_surjective`.
- `Subgroup.not_isConjugate_amalgamated_without_aut`, `Subgroup.natCard_amalgamated_sign_perm_fin3`,
  `Subgroup.not_isConjugate_amalgamated_sign_perm_fin3_top`.
-/

@[expose] public section
open scoped Pointwise
universe u
namespace Subgroup

/-! ### 1. Amalgamated Subgroups of Direct Products -/

section Amalgamated
variable {G₁ G₂ L : Type*} [Group G₁] [Group G₂] [Group L]
/-- The amalgamated (fibered-product) subgroup `{(h, k) ∈ H × K | φ h = ψ k}` of `G₁ × G₂`. -/
def amalgamated (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    Subgroup (G₁ × G₂) where
  carrier := {p : G₁ × G₂ | ∃ (hh : p.1 ∈ H) (hk : p.2 ∈ K), φ ⟨p.1, hh⟩ = ψ ⟨p.2, hk⟩}
  mul_mem' := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ ⟨hh₁, hk₁, h₁₂⟩ ⟨hh₂, hk₂, h₂₂⟩
    refine ⟨H.mul_mem hh₁ hh₂, K.mul_mem hk₁ hk₂, ?_⟩
    change φ (⟨h₁, hh₁⟩ * ⟨h₂, hh₂⟩) = ψ (⟨k₁, hk₁⟩ * ⟨k₂, hk₂⟩); rw [map_mul, map_mul, h₁₂, h₂₂]
  one_mem' := ⟨H.one_mem, K.one_mem, by change φ 1 = ψ 1; rw [map_one, map_one]⟩
  inv_mem' := by
    rintro ⟨h, k⟩ ⟨hh, hk, hhk⟩; refine ⟨H.inv_mem hh, K.inv_mem hk, ?_⟩
    change φ (⟨h, hh⟩⁻¹) = ψ (⟨k, hk⟩⁻¹); rw [map_inv, map_inv, hhk]

/-- Carrier unfolding of `Subgroup.amalgamated`. -/
theorem amalgamated_def (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    (amalgamated H K φ ψ : Set (G₁ × G₂)) =
      {p : G₁ × G₂ | ∃ (hh : p.1 ∈ H) (hk : p.2 ∈ K), φ ⟨p.1, hh⟩ = ψ ⟨p.2, hk⟩} := rfl

@[simp, grind =] theorem mem_amalgamated_iff {H : Subgroup G₁} {K : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} {p : G₁ × G₂} :
    p ∈ amalgamated H K φ ψ ↔ ∃ (hh : p.1 ∈ H) (hk : p.2 ∈ K), φ ⟨p.1, hh⟩ = ψ ⟨p.2, hk⟩ :=
  Iff.rfl

/-- Every amalgamated subgroup `amalgamated H K φ ψ` lies inside `H.prod K`. -/
theorem amalgamated_le_prod (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    amalgamated H K φ ψ ≤ H.prod K := fun _ ⟨hh, hk, _⟩ ↦ ⟨hh, hk⟩

/-- The first projection of `amalgamated H K φ ψ` is contained in `H`. -/
theorem map_fst_amalgamated_le (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    (amalgamated H K φ ψ).map (MonoidHom.fst G₁ G₂) ≤ H := by
  rintro _ ⟨⟨_, _⟩, ⟨hh, -, -⟩, rfl⟩; exact hh

/-- The second projection of `amalgamated H K φ ψ` is contained in `K`. -/
theorem map_snd_amalgamated_le (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    (amalgamated H K φ ψ).map (MonoidHom.snd G₁ G₂) ≤ K := by
  rintro _ ⟨⟨_, _⟩, ⟨-, hk, -⟩, rfl⟩; exact hk

/-- When `ψ : K →* L` is surjective, the first projection of `amalgamated H K φ ψ` equals `H`. -/
theorem map_fst_amalgamated_of_surjective {H : Subgroup G₁} {K : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} (hψ : Function.Surjective ψ) :
    (amalgamated H K φ ψ).map (MonoidHom.fst G₁ G₂) = H :=
  le_antisymm (map_fst_amalgamated_le H K φ ψ) fun h hh ↦
    let ⟨⟨k, hk⟩, hEq⟩ := hψ (φ ⟨h, hh⟩); ⟨(h, k), ⟨hh, hk, hEq.symm⟩, rfl⟩

/-- When `φ : H →* L` is surjective, the second projection of `amalgamated H K φ ψ` equals `K`. -/
theorem map_snd_amalgamated_of_surjective {H : Subgroup G₁} {K : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} (hφ : Function.Surjective φ) :
    (amalgamated H K φ ψ).map (MonoidHom.snd G₁ G₂) = K :=
  le_antisymm (map_snd_amalgamated_le H K φ ψ) fun k hk ↦
    let ⟨⟨h, hh⟩, hEq⟩ := hφ (ψ ⟨k, hk⟩); ⟨(h, k), ⟨hh, hk, hEq⟩, rfl⟩

/-- The first Goursat kernel of `amalgamated H K φ ψ` is `φ.ker.map H.subtype`. -/
@[simp] theorem goursatFst_amalgamated (H : Subgroup G₁) (K : Subgroup G₂)
    (φ : H →* L) (ψ : K →* L) : (amalgamated H K φ ψ).goursatFst = φ.ker.map H.subtype := by
  ext g; simp only [mem_goursatFst, mem_amalgamated_iff, mem_map, MonoidHom.mem_ker, coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨hh, _, hEq⟩ ↦ ⟨hh, hEq.trans (map_one ψ)⟩,
    fun ⟨hh, hker⟩ ↦ ⟨hh, K.one_mem, hker.trans (map_one ψ).symm⟩⟩

/-- The second Goursat kernel of `amalgamated H K φ ψ` is `ψ.ker.map K.subtype`. -/
@[simp] theorem goursatSnd_amalgamated (H : Subgroup G₁) (K : Subgroup G₂)
    (φ : H →* L) (ψ : K →* L) : (amalgamated H K φ ψ).goursatSnd = ψ.ker.map K.subtype := by
  ext k; simp only [mem_goursatSnd, mem_amalgamated_iff, mem_map, MonoidHom.mem_ker, coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hk, hEq⟩ ↦ ⟨hk, hEq.symm.trans (map_one φ)⟩,
    fun ⟨hk, hker⟩ ↦ ⟨H.one_mem, hk, (map_one φ).trans hker.symm⟩⟩

/-- Postcomposing both homomorphisms with `γ : MulAut L` leaves `amalgamated` unchanged. -/
theorem amalgamated_comp_mulAut (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L)
    (γ : MulAut L) :
    amalgamated H K (γ.toMonoidHom.comp φ) (γ.toMonoidHom.comp ψ) = amalgamated H K φ ψ := by
  ext ⟨h, k⟩
  simp only [mem_amalgamated_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    γ.injective.eq_iff]

/-- Amalgamating along the trivial homomorphisms recovers the direct product `H.prod K`. -/
@[simp] theorem amalgamated_one_one (H : Subgroup G₁) (K : Subgroup G₂) :
    amalgamated H K (1 : H →* L) (1 : K →* L) = H.prod K := by
  ext ⟨h, k⟩; simp [Subgroup.mem_prod]

/-- Bridge between `Subgroup.amalgamated` and `QuotientGroup.goursatSubgroup`. -/
theorem amalgamated_eq_map_goursatSubgroup (H : Subgroup G₁) (K : Subgroup G₂)
    (M : Subgroup H) [M.Normal] (N : Subgroup K) [N.Normal] (e : H ⧸ M ≃* K ⧸ N) :
    amalgamated H K (e.toMonoidHom.comp (QuotientGroup.mk' M)) (QuotientGroup.mk' N) =
      (QuotientGroup.goursatSubgroup M N e).map (H.subtype.prodMap K.subtype) := by
  ext ⟨h, k⟩
  simp only [mem_amalgamated_iff, mem_map, QuotientGroup.mem_goursatSubgroup_iff,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply,
    MonoidHom.coe_prodMap, Prod.map_apply, coe_subtype, Prod.exists, Subtype.exists, Prod.mk.injEq]
  exact ⟨fun ⟨hh, hk, hEq⟩ ↦ ⟨h, hh, k, hk, hEq, rfl, rfl⟩,
    fun ⟨_, hh, _, hk, hEq, h1, h2⟩ ↦ ⟨h1 ▸ hh, h2 ▸ hk, by subst h1 h2; exact hEq⟩⟩

private lemma equivSMul_conj_symm_val {G : Type*} [Group G] (H : Subgroup G) (a : G)
    (x : (MulAut.conj a • H : Subgroup G)) :
    ((Subgroup.equivSMul (MulAut.conj a) H).symm x : G) = a⁻¹ * x.1 * a := by
  have h := congrArg Subtype.val ((Subgroup.equivSMul (MulAut.conj a) H).apply_symm_apply x)
  change a * ((Subgroup.equivSMul (MulAut.conj a) H).symm x : G) * a⁻¹ = x.1 at h
  rw [← h]; group

private lemma mem_conj_smul_iff {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    a⁻¹ * x * a ∈ H ↔ x ∈ MulAut.conj a • H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

/-- Explicit conjugation transport of an amalgamated subgroup by `(a, b) : G₁ × G₂`. -/
theorem conj_smul_amalgamated (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L)
    (a : G₁) (b : G₂) :
    MulAut.conj (a, b) • amalgamated H K φ ψ =
      amalgamated (MulAut.conj a • H) (MulAut.conj b • K)
        (φ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.toMonoidHom)
        (ψ.comp (Subgroup.equivSMul (MulAut.conj b) K).symm.toMonoidHom) := by
  ext ⟨x, y⟩; rw [← mem_conj_smul_iff (amalgamated H K φ ψ) (a, b) (x, y)]
  have hinv : (a, b)⁻¹ * (x, y) * (a, b) = (a⁻¹ * x * a, b⁻¹ * y * b) := by
    ext <;> simp [mul_assoc]
  rw [hinv, mem_amalgamated_iff, mem_amalgamated_iff]
  have h1 (hx : a⁻¹ * x * a ∈ H) :
      (Subgroup.equivSMul (MulAut.conj a) H).symm ⟨x, (mem_conj_smul_iff H a x).mp hx⟩ =
        ⟨a⁻¹ * x * a, hx⟩ := Subtype.ext (equivSMul_conj_symm_val H a _)
  have h2 (hy : b⁻¹ * y * b ∈ K) :
      (Subgroup.equivSMul (MulAut.conj b) K).symm ⟨y, (mem_conj_smul_iff K b y).mp hy⟩ =
        ⟨b⁻¹ * y * b, hy⟩ := Subtype.ext (equivSMul_conj_symm_val K b _)
  refine ⟨fun ⟨hx, hy, hEq⟩ ↦ ⟨(mem_conj_smul_iff H a x).mp hx, (mem_conj_smul_iff K b y).mp hy,
    by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h1 hx, h2 hy] using hEq⟩,
    fun ⟨hx', hy', hEq⟩ ↦ ?_⟩
  have hx := (mem_conj_smul_iff H a x).mpr hx'; have hy := (mem_conj_smul_iff K b y).mpr hy'
  refine ⟨hx, hy, ?_⟩
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h1 hx, h2 hy] using hEq
end Amalgamated

/-! ### 2. Goursat Bijections, Existence, and Commutative Quotient Projections -/

section GoursatBijections
/-- A Goursat quotient isomorphism (5-tuple `(H, H₀, K, K₀, θ)`) in `G₁ × G₂`. -/
structure GoursatQuotientIso (G₁ G₂ : Type*) [Group G₁] [Group G₂] where
  /-- First projection subgroup `H ≤ G₁`. -/
  fstSubgroup : Subgroup G₁
  /-- First normal kernel `H₀ ⊴ H`. -/
  fstKer : Subgroup fstSubgroup
  /-- Normality of `H₀` in `H`. -/
  [fstKer_normal : fstKer.Normal]
  /-- Second projection subgroup `K ≤ G₂`. -/
  sndSubgroup : Subgroup G₂
  /-- Second normal kernel `K₀ ⊴ K`. -/
  sndKer : Subgroup sndSubgroup
  /-- Normality of `K₀` in `K`. -/
  [sndKer_normal : sndKer.Normal]
  /-- Canonical quotient isomorphism `θ : H ⧸ H₀ ≃* K ⧸ K₀`. -/
  iso : fstSubgroup ⧸ fstKer ≃* sndSubgroup ⧸ sndKer
attribute [instance] GoursatQuotientIso.fstKer_normal GoursatQuotientIso.sndKer_normal
namespace GoursatQuotientIso
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
/-- The subgroup of `G₁ × G₂` realized by a `GoursatQuotientIso`. -/
def toSubgroup (g : GoursatQuotientIso G₁ G₂) : Subgroup (G₁ × G₂) :=
  amalgamated g.fstSubgroup g.sndSubgroup
    (g.iso.toMonoidHom.comp (QuotientGroup.mk' g.fstKer)) (QuotientGroup.mk' g.sndKer)

/-- Definitional unfolding of `GoursatQuotientIso.toSubgroup`. -/
theorem toSubgroup_def (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup = amalgamated g.fstSubgroup g.sndSubgroup
      (g.iso.toMonoidHom.comp (QuotientGroup.mk' g.fstKer)) (QuotientGroup.mk' g.sndKer) := rfl

@[simp, grind =] theorem mem_toSubgroup_iff (g : GoursatQuotientIso G₁ G₂) {p : G₁ × G₂} :
    p ∈ g.toSubgroup ↔ ∃ (hh : p.1 ∈ g.fstSubgroup) (hk : p.2 ∈ g.sndSubgroup),
      g.iso (QuotientGroup.mk ⟨p.1, hh⟩) = QuotientGroup.mk ⟨p.2, hk⟩ := Iff.rfl

@[simp] theorem map_fst_toSubgroup (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup.map (MonoidHom.fst G₁ G₂) = g.fstSubgroup :=
  map_fst_amalgamated_of_surjective (QuotientGroup.mk'_surjective g.sndKer)

@[simp] theorem map_snd_toSubgroup (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup.map (MonoidHom.snd G₁ G₂) = g.sndSubgroup :=
  map_snd_amalgamated_of_surjective (g.iso.surjective.comp (QuotientGroup.mk'_surjective g.fstKer))

@[simp] theorem goursatFst_toSubgroup (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup.goursatFst = g.fstKer.map g.fstSubgroup.subtype := by
  rw [toSubgroup_def, goursatFst_amalgamated]; congr 1; ext h; simp

@[simp] theorem goursatSnd_toSubgroup (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup.goursatSnd = g.sndKer.map g.sndSubgroup.subtype := by
  rw [toSubgroup_def, goursatSnd_amalgamated, QuotientGroup.ker_mk']

/-- Two `GoursatQuotientIso` structures with the same realized subgroup are equal. -/
theorem toSubgroup_injective : Function.Injective (toSubgroup (G₁ := G₁) (G₂ := G₂)) := by
  rintro ⟨H, H₀, K, K₀, θ⟩ ⟨H', H₀', K', K₀', θ'⟩ hEq
  have hH : H = H' := by
    simpa only [map_fst_toSubgroup] using congrArg (·.map (MonoidHom.fst G₁ G₂)) hEq
  have hK : K = K' := by
    simpa only [map_snd_toSubgroup] using congrArg (·.map (MonoidHom.snd G₁ G₂)) hEq
  subst hH; subst hK
  have hH₀ : H₀ = H₀' := Subgroup.map_injective H.subtype_injective <| by
    simpa only [goursatFst_toSubgroup] using congrArg Subgroup.goursatFst hEq
  have hK₀ : K₀ = K₀' := Subgroup.map_injective K.subtype_injective <| by
    simpa only [goursatSnd_toSubgroup] using congrArg Subgroup.goursatSnd hEq
  subst hH₀; subst hK₀; congr 1; refine MulEquiv.ext fun q ↦ ?_
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (θ (QuotientGroup.mk h))
  have hmem : (h.1, k.1) ∈ (GoursatQuotientIso.mk H H₀ K K₀ θ).toSubgroup := ⟨h.2, k.2, hk.symm⟩
  rw [hEq] at hmem; rcases hmem with ⟨_, _, hEq'⟩; exact hk.symm.trans hEq'.symm

/-- First coordinate projection `g.toSubgroup →* g.fstSubgroup`. -/
def fstProj (g : GoursatQuotientIso G₁ G₂) : g.toSubgroup →* g.fstSubgroup where
  toFun s := ⟨s.1.1, s.2.1⟩; map_one' := rfl; map_mul' _ _ := rfl

/-- Second coordinate projection `g.toSubgroup →* g.sndSubgroup`. -/
def sndProj (g : GoursatQuotientIso G₁ G₂) : g.toSubgroup →* g.sndSubgroup where
  toFun s := ⟨s.1.2, s.2.2.1⟩; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem coe_fstProj (g : GoursatQuotientIso G₁ G₂) (s : g.toSubgroup) :
    (g.fstProj s : G₁) = s.1.1 := rfl

@[simp, grind =] theorem coe_sndProj (g : GoursatQuotientIso G₁ G₂) (s : g.toSubgroup) :
    (g.sndProj s : G₂) = s.1.2 := rfl

/-- The kernel product subgroup `H₀ × K₀` viewed inside `g.toSubgroup`. -/
def kerSubgroup (g : GoursatQuotientIso G₁ G₂) : Subgroup g.toSubgroup :=
  ((g.fstKer.map g.fstSubgroup.subtype).prod
    (g.sndKer.map g.sndSubgroup.subtype)).subgroupOf g.toSubgroup

@[simp, grind =] theorem mem_kerSubgroup_iff (g : GoursatQuotientIso G₁ G₂) {s : g.toSubgroup} :
    s ∈ g.kerSubgroup ↔ g.fstProj s ∈ g.fstKer ∧ g.sndProj s ∈ g.sndKer := by
  simp only [kerSubgroup, mem_subgroupOf, mem_prod, mem_map, coe_subtype, Subtype.exists]
  exact ⟨fun ⟨⟨_, _, hh₀, h1⟩, ⟨_, _, hk₀, h2⟩⟩ ↦ by subst h1; subst h2; exact ⟨hh₀, hk₀⟩,
    fun ⟨hh₀, hk₀⟩ ↦ ⟨⟨s.1.1, s.2.1, hh₀, rfl⟩, ⟨s.1.2, s.2.2.1, hk₀, rfl⟩⟩⟩

/-- Kernel of `p₁ ∘ π₁` equals `g.kerSubgroup`. -/
theorem ker_mk'_comp_fstProj (g : GoursatQuotientIso G₁ G₂) :
    ((QuotientGroup.mk' g.fstKer).comp g.fstProj).ker = g.kerSubgroup := by
  ext s; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_kerSubgroup_iff]
  refine ⟨fun h1 ↦ ⟨h1, ?_⟩, fun h ↦ h.1⟩
  have hrel : g.iso (QuotientGroup.mk (g.fstProj s)) = QuotientGroup.mk (g.sndProj s) := s.2.2.2
  rw [(QuotientGroup.eq_one_iff _).mpr h1, map_one] at hrel
  exact (QuotientGroup.eq_one_iff _).mp hrel.symm

/-- Kernel of `p₂ ∘ π₂` equals `g.kerSubgroup`. -/
theorem ker_mk'_comp_sndProj (g : GoursatQuotientIso G₁ G₂) :
    ((QuotientGroup.mk' g.sndKer).comp g.sndProj).ker = g.kerSubgroup := by
  ext s; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_kerSubgroup_iff]
  refine ⟨fun h2 ↦ ⟨?_, h2⟩, fun h ↦ h.2⟩
  have hrel : g.iso (QuotientGroup.mk (g.fstProj s)) = QuotientGroup.mk (g.sndProj s) := s.2.2.2
  rw [(QuotientGroup.eq_one_iff _).mpr h2] at hrel
  exact (QuotientGroup.eq_one_iff _).mp (g.iso.injective (hrel.trans (map_one g.iso).symm))

/-- `g.kerSubgroup` is normal in `g.toSubgroup`. -/
instance instNormalKerSubgroup (g : GoursatQuotientIso G₁ G₂) : g.kerSubgroup.Normal :=
  g.ker_mk'_comp_fstProj ▸ ((QuotientGroup.mk' g.fstKer).comp g.fstProj).normal_ker

/-- `g.fstProj` is surjective onto `g.fstSubgroup`. -/
theorem fstProj_surjective (g : GoursatQuotientIso G₁ G₂) : Function.Surjective g.fstProj :=
  fun ⟨h, hh⟩ ↦ let ⟨⟨k, hk⟩, hEq⟩ := QuotientGroup.mk_surjective (g.iso (QuotientGroup.mk ⟨h, hh⟩))
    ⟨⟨(h, k), hh, hk, hEq.symm⟩, rfl⟩

/-- `g.sndProj` is surjective onto `g.sndSubgroup`. -/
theorem sndProj_surjective (g : GoursatQuotientIso G₁ G₂) : Function.Surjective g.sndProj :=
  fun ⟨k, hk⟩ ↦
    let ⟨⟨h, hh⟩, hEq⟩ := QuotientGroup.mk_surjective (g.iso.symm (QuotientGroup.mk ⟨k, hk⟩))
    ⟨⟨(h, k), hh, hk, by
      change g.iso (QuotientGroup.mk ⟨h, hh⟩) = QuotientGroup.mk ⟨k, hk⟩
      rw [hEq, MulEquiv.apply_symm_apply]⟩, rfl⟩

/-- Quotient isomorphism `α₁ : g.toSubgroup ⧸ g.kerSubgroup ≃* g.fstSubgroup ⧸ g.fstKer`. -/
noncomputable def quotientFstEquiv (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup ⧸ g.kerSubgroup ≃* g.fstSubgroup ⧸ g.fstKer :=
  QuotientGroup.liftEquiv g.kerSubgroup
    ((QuotientGroup.mk'_surjective g.fstKer).comp g.fstProj_surjective) g.ker_mk'_comp_fstProj.symm

/-- Quotient isomorphism `α₂ : g.toSubgroup ⧸ g.kerSubgroup ≃* g.sndSubgroup ⧸ g.sndKer`. -/
noncomputable def quotientSndEquiv (g : GoursatQuotientIso G₁ G₂) :
    g.toSubgroup ⧸ g.kerSubgroup ≃* g.sndSubgroup ⧸ g.sndKer :=
  QuotientGroup.liftEquiv g.kerSubgroup
    ((QuotientGroup.mk'_surjective g.sndKer).comp g.sndProj_surjective) g.ker_mk'_comp_sndProj.symm

@[simp, grind =] theorem quotientFstEquiv_mk (g : GoursatQuotientIso G₁ G₂) (s : g.toSubgroup) :
    g.quotientFstEquiv (QuotientGroup.mk s) = QuotientGroup.mk (g.fstProj s) := rfl

@[simp, grind =] theorem quotientSndEquiv_mk (g : GoursatQuotientIso G₁ G₂) (s : g.toSubgroup) :
    g.quotientSndEquiv (QuotientGroup.mk s) = QuotientGroup.mk (g.sndProj s) := rfl

/-- Commutative triangle `θ ∘ α₁ = α₂`. -/
theorem quotientFstEquiv_trans_iso (g : GoursatQuotientIso G₁ G₂) :
    g.quotientFstEquiv.trans g.iso = g.quotientSndEquiv := by
  refine MulEquiv.ext fun q ↦ ?_; obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q; exact s.2.2.2
end GoursatQuotientIso

section GoursatEquivs
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
/-- Restriction of `S ≤ G₁ × G₂` to the product of its two coordinate projections. -/
def restrictToProjections (S : Subgroup (G₁ × G₂)) :
    Subgroup ((S.map (MonoidHom.fst G₁ G₂)) × (S.map (MonoidHom.snd G₁ G₂))) :=
  (((MonoidHom.fst G₁ G₂).subgroupMap S).prod ((MonoidHom.snd G₁ G₂).subgroupMap S)).range

@[simp, grind =] theorem mem_restrictToProjections_iff (S : Subgroup (G₁ × G₂))
    (p : (S.map (MonoidHom.fst G₁ G₂)) × (S.map (MonoidHom.snd G₁ G₂))) :
    p ∈ restrictToProjections S ↔ (p.1.1, p.2.1) ∈ S :=
  ⟨fun ⟨⟨⟨_, _⟩, hmem⟩, hEq⟩ ↦
      (congrArg (fun q ↦ q.1.1) hEq) ▸ (congrArg (fun q ↦ q.2.1) hEq) ▸ hmem,
    fun hmem ↦ ⟨⟨(p.1.1, p.2.1), hmem⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩⟩

/-- First projection from `restrictToProjections S` onto `S.map fst` is surjective. -/
theorem surjective_fst_restrictToProjections (S : Subgroup (G₁ × G₂)) :
    Function.Surjective (Prod.fst ∘ (restrictToProjections S).subtype) := by
  rintro ⟨_, ⟨⟨h', k⟩, hmem, rfl⟩⟩
  exact ⟨⟨(⟨h', ⟨(h', k), hmem, rfl⟩⟩, ⟨k, ⟨(h', k), hmem, rfl⟩⟩),
    (mem_restrictToProjections_iff S _).mpr hmem⟩, rfl⟩

/-- Second projection from `restrictToProjections S` onto `S.map snd` is surjective. -/
theorem surjective_snd_restrictToProjections (S : Subgroup (G₁ × G₂)) :
    Function.Surjective (Prod.snd ∘ (restrictToProjections S).subtype) := by
  rintro ⟨_, ⟨⟨h, k'⟩, hmem, rfl⟩⟩
  exact ⟨⟨(⟨h, ⟨(h, k'), hmem, rfl⟩⟩, ⟨k', ⟨(h, k'), hmem, rfl⟩⟩),
    (mem_restrictToProjections_iff S _).mpr hmem⟩, rfl⟩

/-- Canonical `GoursatQuotientIso` associated to a subgroup `S ≤ G₁ × G₂`. -/
noncomputable def toGoursatQuotientIso (S : Subgroup (G₁ × G₂)) : GoursatQuotientIso G₁ G₂ :=
  have := normal_goursatFst (surjective_fst_restrictToProjections S)
  have := normal_goursatSnd (surjective_snd_restrictToProjections S)
  { fstSubgroup := S.map (MonoidHom.fst G₁ G₂), fstKer := (restrictToProjections S).goursatFst
    sndSubgroup := S.map (MonoidHom.snd G₁ G₂), sndKer := (restrictToProjections S).goursatSnd
    iso := Subgroup.goursatMulEquiv
      (surjective_fst_restrictToProjections S) (surjective_snd_restrictToProjections S) }

@[simp] theorem toSubgroup_toGoursatQuotientIso (S : Subgroup (G₁ × G₂)) :
    (toGoursatQuotientIso S).toSubgroup = S := by
  ext ⟨h, k⟩
  have h1 := surjective_fst_restrictToProjections S
  have h2 := surjective_snd_restrictToProjections S
  have := normal_goursatFst h1; have := normal_goursatSnd h2
  rw [GoursatQuotientIso.mem_toSubgroup_iff]
  exact ⟨fun ⟨hh, hk, hEq⟩ ↦ (mem_restrictToProjections_iff S (⟨h, hh⟩, ⟨k, hk⟩)).mp
      ((Subgroup.mem_iff_goursatMulEquiv_mk_eq h1 h2).mpr hEq),
    fun hmem ↦ ⟨⟨(h, k), hmem, rfl⟩, ⟨(h, k), hmem, rfl⟩,
      (Subgroup.mem_iff_goursatMulEquiv_mk_eq h1 h2).mp
        ((mem_restrictToProjections_iff S (⟨h, ⟨(h, k), hmem, rfl⟩⟩, ⟨k, ⟨(h, k), hmem, rfl⟩⟩)).mpr
          hmem)⟩⟩

/-- Explicit Goursat 5-tuple bijection `Subgroup (G₁ × G₂) ≃ GoursatQuotientIso G₁ G₂`. -/
noncomputable def goursatQuotientIsoEquiv : Subgroup (G₁ × G₂) ≃ GoursatQuotientIso G₁ G₂ where
  toFun := toGoursatQuotientIso; invFun := GoursatQuotientIso.toSubgroup
  left_inv := toSubgroup_toGoursatQuotientIso
  right_inv _ := GoursatQuotientIso.toSubgroup_injective (toSubgroup_toGoursatQuotientIso _)

@[simp, grind =] theorem goursatQuotientIsoEquiv_symm_apply (g : GoursatQuotientIso G₁ G₂) :
    goursatQuotientIsoEquiv.symm g = g.toSubgroup := rfl

@[simp] theorem goursatQuotientIsoEquiv_fstSubgroup (S : Subgroup (G₁ × G₂)) :
    (goursatQuotientIsoEquiv S).fstSubgroup = S.map (MonoidHom.fst G₁ G₂) := rfl

@[simp] theorem goursatQuotientIsoEquiv_sndSubgroup (S : Subgroup (G₁ × G₂)) :
    (goursatQuotientIsoEquiv S).sndSubgroup = S.map (MonoidHom.snd G₁ G₂) := rfl
end GoursatEquivs

/-- A Goursat quotient epimorphism (4-tuple `(H, K, K₀, φ)`) in `G₁ × G₂`. -/
structure GoursatQuotientEpi (G₁ G₂ : Type*) [Group G₁] [Group G₂] where
  /-- First projection subgroup `H ≤ G₁`. -/
  fstSubgroup : Subgroup G₁
  /-- Second projection subgroup `K ≤ G₂`. -/
  sndSubgroup : Subgroup G₂
  /-- Second normal kernel `K₀ ⊴ K`. -/
  sndKer : Subgroup sndSubgroup
  /-- Normality of `K₀` in `K`. -/
  [sndKer_normal : sndKer.Normal]
  /-- Quotient epimorphism `φ : H →* K ⧸ K₀`. -/
  hom : fstSubgroup →* sndSubgroup ⧸ sndKer
  /-- Surjectivity of `φ`. -/
  surjective : Function.Surjective hom

attribute [instance] GoursatQuotientEpi.sndKer_normal

namespace GoursatQuotientEpi
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
/-- The subgroup of `G₁ × G₂` realized by a `GoursatQuotientEpi`. -/
def toSubgroup (e : GoursatQuotientEpi G₁ G₂) : Subgroup (G₁ × G₂) :=
  amalgamated e.fstSubgroup e.sndSubgroup e.hom (QuotientGroup.mk' e.sndKer)

/-- Definitional unfolding of `GoursatQuotientEpi.toSubgroup`. -/
theorem toSubgroup_def (e : GoursatQuotientEpi G₁ G₂) :
    e.toSubgroup = amalgamated e.fstSubgroup e.sndSubgroup e.hom (QuotientGroup.mk' e.sndKer) := rfl

@[simp, grind =] theorem mem_toSubgroup_iff (e : GoursatQuotientEpi G₁ G₂) {p : G₁ × G₂} :
    p ∈ e.toSubgroup ↔ ∃ (hh : p.1 ∈ e.fstSubgroup) (hk : p.2 ∈ e.sndSubgroup),
      e.hom ⟨p.1, hh⟩ = QuotientGroup.mk ⟨p.2, hk⟩ := Iff.rfl
end GoursatQuotientEpi

section GoursatEpiEquivs
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
/-- Explicit bijection between Goursat 5-tuples and Goursat 4-tuples. -/
noncomputable def goursatQuotientIsoEquivEpi :
    GoursatQuotientIso G₁ G₂ ≃ GoursatQuotientEpi G₁ G₂ where
  toFun g :=
    { fstSubgroup := g.fstSubgroup, sndSubgroup := g.sndSubgroup, sndKer := g.sndKer
      hom := g.iso.toMonoidHom.comp (QuotientGroup.mk' g.fstKer)
      surjective := g.iso.surjective.comp (QuotientGroup.mk'_surjective g.fstKer) }
  invFun e :=
    { fstSubgroup := e.fstSubgroup, fstKer := e.hom.ker
      sndSubgroup := e.sndSubgroup, sndKer := e.sndKer
      iso := QuotientGroup.quotientKerEquivOfSurjective e.hom e.surjective }
  left_inv _ := GoursatQuotientIso.toSubgroup_injective (by ext ⟨h, k⟩; rfl)
  right_inv e := by cases e; congr 1

/-- Explicit Goursat 4-tuple bijection `Subgroup (G₁ × G₂) ≃ GoursatQuotientEpi G₁ G₂`. -/
noncomputable def goursatQuotientEpiEquiv : Subgroup (G₁ × G₂) ≃ GoursatQuotientEpi G₁ G₂ :=
  goursatQuotientIsoEquiv.trans goursatQuotientIsoEquivEpi

@[simp, grind =] theorem goursatQuotientEpiEquiv_symm_apply (e : GoursatQuotientEpi G₁ G₂) :
    goursatQuotientEpiEquiv.symm e = e.toSubgroup := by ext ⟨h, k⟩; rfl
end GoursatEpiEquivs

/-- Every subgroup `S ≤ G₁ × G₂` is an amalgamated subgroup of its two coordinate projections
along a pair of surjective homomorphisms onto a common quotient group `L`. -/
theorem exists_amalgamated_eq {G₁ : Type*} {G₂ : Type u} [Group G₁] [Group G₂]
    (S : Subgroup (G₁ × G₂)) :
    ∃ (L : Type u) (_ : Group L)
      (φ : S.map (MonoidHom.fst G₁ G₂) →* L) (ψ : S.map (MonoidHom.snd G₁ G₂) →* L),
      Function.Surjective φ ∧ Function.Surjective ψ ∧
        S = amalgamated (S.map (MonoidHom.fst G₁ G₂)) (S.map (MonoidHom.snd G₁ G₂)) φ ψ := by
  let e := goursatQuotientEpiEquiv S
  refine ⟨e.sndSubgroup ⧸ e.sndKer, inferInstance, e.hom, QuotientGroup.mk' e.sndKer,
    e.surjective, QuotientGroup.mk'_surjective e.sndKer, ?_⟩
  have hsymm := goursatQuotientEpiEquiv.symm_apply_apply S
  rw [goursatQuotientEpiEquiv_symm_apply] at hsymm; exact hsymm.symm
end GoursatBijections

/-! ### 3. Equality Criterion and Cardinality Formula -/

section EqualityAndCardinality
variable {G₁ G₂ L : Type*} [Group G₁] [Group G₂] [Group L]

/-- Equality criterion for amalgamated subgroups: when `φ, φ' : H →* L` are surjective,
`amalgamated H K φ ψ = amalgamated H K φ' ψ'` iff `∃ γ : MulAut L, φ = γ ∘ φ' ∧ ψ = γ ∘ ψ'`. -/
theorem amalgamated_eq_amalgamated_iff {H : Subgroup G₁} {K : Subgroup G₂}
    {φ φ' : H →* L} {ψ ψ' : K →* L}
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') :
    amalgamated H K φ ψ = amalgamated H K φ' ψ' ↔
      ∃ γ : MulAut L, φ = γ.toMonoidHom.comp φ' ∧ ψ = γ.toMonoidHom.comp ψ' := by
  refine ⟨fun hEq ↦ ?_, fun ⟨γ, h1, h2⟩ ↦ h1 ▸ h2 ▸ amalgamated_comp_mulAut H K φ' ψ' γ⟩
  have hker : φ.ker = φ'.ker := Subgroup.map_injective H.subtype_injective <| by
    rw [← goursatFst_amalgamated H K φ ψ, ← goursatFst_amalgamated H K φ' ψ', hEq]
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let e' := QuotientGroup.quotientKerEquivOfSurjective φ' hφ'
  let γ : MulAut L := (e'.symm.trans (QuotientGroup.quotientMulEquivOfEq hker.symm)).trans e
  have hγφ : φ = γ.toMonoidHom.comp φ' := by
    ext h
    have hmk' : e'.symm (φ' h) = (h : H ⧸ φ'.ker) :=
      e'.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, γ, MulEquiv.trans_apply, hmk',
      QuotientGroup.quotientMulEquivOfEq_mk]; rfl
  refine ⟨γ, hγφ, ?_⟩
  ext k; obtain ⟨h, hh⟩ := hφ' (ψ' k)
  have hmem : (h.1, k.1) ∈ amalgamated H K φ ψ := by rw [hEq]; exact ⟨h.2, k.2, hh⟩
  rcases hmem with ⟨_, _, hφψ⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hh]
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
    hφψ.symm.trans (DFunLike.congr_fun hγφ h)

/-- Computable fiber decomposition of an amalgamated subgroup over `L`. -/
def amalgamatedFiberEquiv (H : Subgroup G₁) (K : Subgroup G₂) (φ : H →* L) (ψ : K →* L) :
    amalgamated H K φ ψ ≃ Σ l : L, {h : H // φ h = l} × {k : K // ψ k = l} where
  toFun p :=
    have hh : p.1.1 ∈ H := let ⟨hh, _, _⟩ := p.2; hh
    have hk : p.1.2 ∈ K := let ⟨_, hk, _⟩ := p.2; hk
    have hEq : φ ⟨p.1.1, hh⟩ = ψ ⟨p.1.2, hk⟩ := let ⟨_, _, h⟩ := p.2; h
    ⟨φ ⟨p.1.1, hh⟩, ⟨⟨p.1.1, hh⟩, rfl⟩, ⟨⟨p.1.2, hk⟩, hEq.symm⟩⟩
  invFun q := ⟨(q.2.1.1.1, q.2.2.1.1), q.2.1.1.2, q.2.2.1.2, q.2.1.2.trans q.2.2.2.symm⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv | ⟨_, ⟨⟨_, _⟩, hφh⟩, ⟨⟨_, _⟩, _⟩⟩ => Sigma.ext hφh (by subst hφh; rfl)

@[simp, grind =] theorem amalgamatedFiberEquiv_fst (H : Subgroup G₁) (K : Subgroup G₂)
    (φ : H →* L) (ψ : K →* L) (p : amalgamated H K φ ψ) :
    (amalgamatedFiberEquiv H K φ ψ p).1 = φ ⟨p.1.1, p.2.1⟩ := rfl

@[simp, grind =] theorem amalgamatedFiberEquiv_symm_apply (H : Subgroup G₁) (K : Subgroup G₂)
    (φ : H →* L) (ψ : K →* L) (q : Σ l : L, {h : H // φ h = l} × {k : K // ψ k = l}) :
    ((amalgamatedFiberEquiv H K φ ψ).symm q : G₁ × G₂) = (q.2.1.1.1, q.2.2.1.1) := rfl

/-- For surjective `φ : H →* L` and `ψ : K →* L`, `amalgamated H K φ ψ ≃ φ.ker × L × ψ.ker`. -/
noncomputable def amalgamatedEquivKerProd {H : Subgroup G₁} {K : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    amalgamated H K φ ψ ≃ φ.ker × L × ψ.ker where
  toFun p :=
    let l := φ ⟨p.1.1, p.2.1⟩
    (⟨(hφ l).choose⁻¹ * ⟨p.1.1, p.2.1⟩, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (hφ l).choose_spec, inv_mul_cancel]⟩,
     l, ⟨(hψ l).choose⁻¹ * ⟨p.1.2, p.2.2.1⟩, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (hψ l).choose_spec, ← p.2.2.2, inv_mul_cancel]⟩)
  invFun q :=
    ⟨(((hφ q.2.1).choose * q.1.1 : H).1, ((hψ q.2.1).choose * q.2.2.1 : K).1),
      ((hφ q.2.1).choose * q.1.1).2, ((hψ q.2.1).choose * q.2.2.1).2, by
      rw [map_mul, (hφ q.2.1).choose_spec, MonoidHom.mem_ker.mp q.1.2, mul_one,
        map_mul, (hψ q.2.1).choose_spec, MonoidHom.mem_ker.mp q.2.2.2, mul_one]⟩
  left_inv p := Subtype.ext <| Prod.ext
    (congrArg Subtype.val (mul_inv_cancel_left (hφ (φ ⟨p.1.1, p.2.1⟩)).choose ⟨p.1.1, p.2.1⟩))
    (congrArg Subtype.val (mul_inv_cancel_left (hψ (φ ⟨p.1.1, p.2.1⟩)).choose ⟨p.1.2, p.2.2.1⟩))
  right_inv q := by
    have hl : φ ((hφ q.2.1).choose * q.1.1) = q.2.1 := by
      rw [map_mul, (hφ q.2.1).choose_spec, MonoidHom.mem_ker.mp q.1.2, mul_one]
    exact Prod.ext (Subtype.ext (by change (hφ _).choose⁻¹ * _ = _; rw [hl, inv_mul_cancel_left]))
      (Prod.ext hl (Subtype.ext (by change (hψ _).choose⁻¹ * _ = _; rw [hl, inv_mul_cancel_left])))

/-- Unconditional cardinality formula for amalgamated subgroups along surjective homomorphisms. -/
theorem natCard_amalgamated {H : Subgroup G₁} {K : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    Nat.card (amalgamated H K φ ψ) = Nat.card φ.ker * Nat.card L * Nat.card ψ.ker := by
  rw [Nat.card_congr (amalgamatedEquivKerProd hφ hψ), Nat.card_prod, Nat.card_prod, mul_assoc]
end EqualityAndCardinality

/-! ### 4. Conjugacy Criteria and Normalizer--Automorphism Orbits -/

section Conjugacy
variable {G₁ G₂ L : Type*} [Group G₁] [Group G₂] [Group L]
private lemma conj_comp_eq_of_eq {G : Type*} [Group G] {H : Subgroup G} {φ : H →* L}
    {a : G} {φ' : (MulAut.conj a • H : Subgroup G) →* L} {α : MulAut L}
    (hα : φ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.toMonoidHom = α.toMonoidHom.comp φ')
    (h : H) : α (φ' ⟨a * h.1 * a⁻¹, ⟨h.1, h.2, rfl⟩⟩) = φ h := by
  have hval := (DFunLike.congr_fun hα ⟨a * h.1 * a⁻¹, ⟨h.1, h.2, rfl⟩⟩).symm
  have heq : (Subgroup.equivSMul (MulAut.conj a) H).symm ⟨a * h.1 * a⁻¹, ⟨h.1, h.2, rfl⟩⟩ = h :=
    Subtype.ext ((equivSMul_conj_symm_val H a _).trans (by group))
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heq] using hval

private lemma eq_of_conj_comp_eq {G : Type*} [Group G] {H : Subgroup G} {φ : H →* L}
    {a : G} {φ' : (MulAut.conj a • H : Subgroup G) →* L} {α : MulAut L}
    (hα : ∀ h : H, α (φ' ⟨a * h.1 * a⁻¹, ⟨h.1, h.2, rfl⟩⟩) = φ h) :
    φ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.toMonoidHom = α.toMonoidHom.comp φ' := by
  ext ⟨x, hx⟩
  let h₀ := (Subgroup.equivSMul (MulAut.conj a) H).symm ⟨x, hx⟩
  have hEq := (hα h₀).symm
  have hsub : (⟨a * h₀.1 * a⁻¹, ⟨h₀.1, h₀.2, rfl⟩⟩ : (MulAut.conj a • H : Subgroup G)) = ⟨x, hx⟩ :=
    Subtype.ext (by dsimp only [h₀]; rw [equivSMul_conj_symm_val]; group)
  rw [hsub] at hEq; exact hEq

/-- Conjugacy criterion for amalgamated subgroups of `G₁ × G₂` along surjective homomorphisms. -/
theorem isConjugate_amalgamated_iff
    {H H' : Subgroup G₁} {K K' : Subgroup G₂}
    {φ : H →* L} {ψ : K →* L} {φ' : H' →* L} {ψ' : K' →* L}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hφ' : Function.Surjective φ') (hψ' : Function.Surjective ψ') :
    Subgroup.IsConjugate (amalgamated H K φ ψ) (amalgamated H' K' φ' ψ') ↔
      ∃ (a : G₁) (b : G₂) (α : MulAut L)
        (ha : MulAut.conj a • H = H') (hb : MulAut.conj b • K = K'),
        (∀ h : H, α (φ' ⟨a * h.1 * a⁻¹, ha ▸ ⟨h.1, h.2, rfl⟩⟩) = φ h) ∧
        (∀ k : K, α (ψ' ⟨b * k.1 * b⁻¹, hb ▸ ⟨k.1, k.2, rfl⟩⟩) = ψ k) := by
  rw [Subgroup.isConjugate_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hconj⟩
    have hφa : Function.Surjective
        (φ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.toMonoidHom) :=
      hφ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.surjective
    have hψb : Function.Surjective
        (ψ.comp (Subgroup.equivSMul (MulAut.conj b) K).symm.toMonoidHom) :=
      hψ.comp (Subgroup.equivSMul (MulAut.conj b) K).symm.surjective
    have ha : MulAut.conj a • H = H' := by
      have h := congrArg (·.map (MonoidHom.fst G₁ G₂)) hconj
      rwa [conj_smul_amalgamated, map_fst_amalgamated_of_surjective hψb,
        map_fst_amalgamated_of_surjective hψ'] at h
    have hb : MulAut.conj b • K = K' := by
      have h := congrArg (·.map (MonoidHom.snd G₁ G₂)) hconj
      rwa [conj_smul_amalgamated, map_snd_amalgamated_of_surjective hφa,
        map_snd_amalgamated_of_surjective hφ'] at h
    rw [conj_smul_amalgamated] at hconj; subst ha; subst hb
    obtain ⟨α, hαφ, hαψ⟩ := (amalgamated_eq_amalgamated_iff hφa hφ').mp hconj
    exact ⟨a, b, α, rfl, rfl, conj_comp_eq_of_eq hαφ, conj_comp_eq_of_eq hαψ⟩
  · rintro ⟨a, b, α, ha, hb, hαφ, hαψ⟩
    refine ⟨(a, b), ?_⟩; rw [conj_smul_amalgamated]; subst ha; subst hb
    have hφa : Function.Surjective
        (φ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.toMonoidHom) :=
      hφ.comp (Subgroup.equivSMul (MulAut.conj a) H).symm.surjective
    exact (amalgamated_eq_amalgamated_iff hφa hφ').mpr
      ⟨α, eq_of_conj_comp_eq hαφ, eq_of_conj_comp_eq hαψ⟩

/-- Same-factor specialization of `Subgroup.isConjugate_amalgamated_iff` via normalizers. -/
theorem isConjugate_amalgamated_same_factors_iff
    {H : Subgroup G₁} {K : Subgroup G₂} {φ φ' : H →* L} {ψ ψ' : K →* L}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (hφ' : Function.Surjective φ') (hψ' : Function.Surjective ψ') :
    Subgroup.IsConjugate (amalgamated H K φ ψ) (amalgamated H K φ' ψ') ↔
      ∃ (a : Subgroup.normalizer (H : Set G₁)) (b : Subgroup.normalizer (K : Set G₂))
        (α : MulAut L),
        (∀ h : H, α (φ' ⟨a.1 * h.1 * a.1⁻¹, (Subgroup.mem_normalizer_iff.mp a.2 h.1).mp h.2⟩) =
          φ h) ∧
        (∀ k : K, α (ψ' ⟨b.1 * k.1 * b.1⁻¹, (Subgroup.mem_normalizer_iff.mp b.2 k.1).mp k.2⟩) =
          ψ k) := by
  rw [isConjugate_amalgamated_iff hφ hψ hφ' hψ']
  exact ⟨fun ⟨a, b, α, ha, hb, hαφ, hαψ⟩ ↦
      ⟨⟨a, Subgroup.mem_normalizer_iff_map_conj_eq.mpr
          ((Subgroup.pointwise_smul_def (a := MulAut.conj a) H).symm.trans ha)⟩,
        ⟨b, Subgroup.mem_normalizer_iff_map_conj_eq.mpr
          ((Subgroup.pointwise_smul_def (a := MulAut.conj b) K).symm.trans hb)⟩, α, hαφ, hαψ⟩,
    fun ⟨a, b, α, hαφ, hαψ⟩ ↦
      ⟨a.1, b.1, α, (Subgroup.pointwise_smul_def (a := MulAut.conj a.1) H).trans
          (Subgroup.mem_normalizer_iff_map_conj_eq.mp a.2),
        (Subgroup.pointwise_smul_def (a := MulAut.conj b.1) K).trans
          (Subgroup.mem_normalizer_iff_map_conj_eq.mp b.2), hαφ, hαψ⟩⟩
end Conjugacy

section EpiWithKerSingle
variable {G : Type*} [Group G]

/-- A surjective homomorphism `toMonoidHom : H →* L` whose kernel pushes forward in `G` to `H₀`. -/
@[ext] structure EpiWithKer (H H₀ : Subgroup G) (L : Type*) [Group L] where
  /-- Underlying group homomorphism `H →* L`. -/
  toMonoidHom : H →* L
  /-- Surjectivity of `toMonoidHom`. -/
  surjective : Function.Surjective toMonoidHom
  /-- Image of `toMonoidHom.ker` in `G` equals `H₀`. -/
  ker_map_eq : toMonoidHom.ker.map H.subtype = H₀

/-- Conjugation automorphism of `H` induced by `a ∈ N_G(H₀) ∩ N_G(H)`. -/
def normalizerConjHom {H H₀ : Subgroup G}
    (a : (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G)) :
    H →* H where
  toFun h := ⟨a.1⁻¹ * h.1 * a.1, (Subgroup.mem_normalizer_iff''.mp a.2.2 h.1).mp h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

/-- `Subgroup.normalizerConjHom` is surjective. -/
theorem normalizerConjHom_surjective {H H₀ : Subgroup G}
    (a : (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G)) :
    Function.Surjective (normalizerConjHom a) := fun h ↦
  ⟨⟨a.1 * h.1 * a.1⁻¹, (Subgroup.mem_normalizer_iff.mp a.2.2 h.1).mp h.2⟩,
    Subtype.ext (by simp [normalizerConjHom, mul_assoc])⟩

/-- Left action of `N_G(H₀) ∩ N_G(H)` on `EpiWithKer H H₀ L` by `(a • φ)(h) = φ(a⁻¹ h a)`. -/
instance instMulActionNormalizerEpiWithKer (H H₀ : Subgroup G) (L : Type*) [Group L] :
    MulAction (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G)
      (EpiWithKer H H₀ L) where
  smul a φ :=
    { toMonoidHom := φ.toMonoidHom.comp (normalizerConjHom a)
      surjective := φ.surjective.comp (normalizerConjHom_surjective a)
      ker_map_eq := by
        have hmem_ker (x : H) : φ.toMonoidHom x = 1 ↔ x.1 ∈ H₀ := by
          have hk := SetLike.ext_iff.mp φ.ker_map_eq x.1
          simp only [mem_map, MonoidHom.mem_ker, coe_subtype, Subtype.exists, exists_and_right,
            exists_eq_right] at hk
          exact ⟨fun h ↦ hk.mp ⟨x.2, h⟩, fun h ↦ (hk.mpr h).2⟩
        ext g; simp only [mem_map, MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype,
          Subtype.exists]
        refine ⟨fun ⟨x, hx, hxker, hEq⟩ ↦ ?_, fun hg₀ ↦ ?_⟩
        · subst hEq
          simpa [normalizerConjHom, mul_assoc] using (Subgroup.mem_normalizer_iff.mp a.2.1 _).mp
            ((hmem_ker (normalizerConjHom a ⟨x, hx⟩)).mp hxker)
        · rcases (SetLike.ext_iff.mp φ.ker_map_eq g).mpr hg₀ with ⟨x, _, rfl⟩
          exact ⟨x.1, x.2, (hmem_ker (normalizerConjHom a x)).mpr
            ((Subgroup.mem_normalizer_iff''.mp a.2.1 x.1).mp hg₀), rfl⟩ }
  one_smul φ := EpiWithKer.ext <| MonoidHom.ext fun h ↦
    congrArg φ.toMonoidHom (Subtype.ext (by simp [normalizerConjHom]))
  mul_smul a₁ a₂ φ := EpiWithKer.ext <| MonoidHom.ext fun h ↦
    congrArg φ.toMonoidHom (Subtype.ext (by simp [normalizerConjHom, mul_assoc]))

@[simp, grind =] theorem normalizer_smul_epiWithKer_apply {H H₀ : Subgroup G} {L : Type*} [Group L]
    (a : (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G))
    (φ : EpiWithKer H H₀ L) (h : H) :
    (a • φ).toMonoidHom h =
      φ.toMonoidHom ⟨a.1⁻¹ * h.1 * a.1, (Subgroup.mem_normalizer_iff''.mp a.2.2 h.1).mp h.2⟩ := rfl

/-- Postcomposition of `φ : EpiWithKer H H₀ L` by an automorphism `γ : MulAut L`. -/
def compMulAutEpiWithKer {H H₀ : Subgroup G} {L : Type*} [Group L]
    (γ : MulAut L) (φ : EpiWithKer H H₀ L) : EpiWithKer H H₀ L where
  toMonoidHom := γ.toMonoidHom.comp φ.toMonoidHom
  surjective := γ.surjective.comp φ.surjective
  ker_map_eq := by
    have hker : (γ.toMonoidHom.comp φ.toMonoidHom).ker = φ.toMonoidHom.ker := by ext x; simp
    rw [hker, φ.ker_map_eq]

private lemma mem_normalizer_ker_of_conj_aut {H H₀ : Subgroup G} {L : Type*} [Group L]
    {φ φ' : EpiWithKer H H₀ L} {a : Subgroup.normalizer (H : Set G)} {α : MulAut L}
    (hα : ∀ h : H, α (φ'.toMonoidHom ⟨a.1 * h.1 * a.1⁻¹,
      (Subgroup.mem_normalizer_iff.mp a.2 h.1).mp h.2⟩) = φ.toMonoidHom h) :
    a.1 ∈ Subgroup.normalizer (H₀ : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]; ext x; simp only [mem_map]
  have hk₁ := SetLike.ext_iff.mp φ.ker_map_eq; have hk₂ := SetLike.ext_iff.mp φ'.ker_map_eq
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hEq; obtain ⟨⟨h, hh⟩, hph, rfl⟩ := (hk₁ y).mpr hy
    refine (hk₂ _).mp ⟨⟨a.1 * h * a.1⁻¹, (Subgroup.mem_normalizer_iff.mp a.2 h).mp hh⟩, ?_, rfl⟩
    have h1 := hα ⟨h, hh⟩; rw [MonoidHom.mem_ker.mp hph] at h1
    exact MonoidHom.mem_ker.mpr (α.injective (h1.trans (map_one α).symm))
  · obtain ⟨⟨z, hz⟩, hqz, rfl⟩ := (hk₂ x).mpr hx
    refine ⟨a.1⁻¹ * z * a.1, (hk₁ _).mp
      ⟨⟨a.1⁻¹ * z * a.1, (Subgroup.mem_normalizer_iff''.mp a.2 z).mp hz⟩, ?_, rfl⟩,
      by simp [MulAut.conj_apply, mul_assoc]⟩
    have h1 := hα ⟨a.1⁻¹ * z * a.1, (Subgroup.mem_normalizer_iff''.mp a.2 z).mp hz⟩
    have hsub : (⟨a.1 * (a.1⁻¹ * z * a.1) * a.1⁻¹,
        (Subgroup.mem_normalizer_iff.mp a.2 _).mp
          ((Subgroup.mem_normalizer_iff''.mp a.2 z).mp hz)⟩ : H) = ⟨z, hz⟩ := Subtype.ext (by group)
    rw [hsub, MonoidHom.mem_ker.mp hqz, map_one] at h1; exact MonoidHom.mem_ker.mpr h1.symm

private lemma compMulAut_smul_eq_of_conj_aut {H H₀ : Subgroup G} {L : Type*} [Group L]
    {φ φ' : EpiWithKer H H₀ L} {a : Subgroup.normalizer (H : Set G)} {α : MulAut L}
    (hα : ∀ h : H, α (φ'.toMonoidHom ⟨a.1 * h.1 * a.1⁻¹,
      (Subgroup.mem_normalizer_iff.mp a.2 h.1).mp h.2⟩) = φ.toMonoidHom h) :
    compMulAutEpiWithKer α.symm
      ((⟨a.1, mem_normalizer_ker_of_conj_aut hα, a.2⟩ :
        (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G)) • φ) =
      φ' := by
  refine EpiWithKer.ext <| MonoidHom.ext fun h ↦ α.injective ?_
  change α (α.symm (φ.toMonoidHom ⟨a.1⁻¹ * h.1 * a.1, _⟩)) = α (φ'.toMonoidHom h)
  rw [MulEquiv.apply_symm_apply]
  have hEq := hα ⟨a.1⁻¹ * h.1 * a.1, (Subgroup.mem_normalizer_iff''.mp a.2 h.1).mp h.2⟩
  have hsub : (⟨a.1 * (a.1⁻¹ * h.1 * a.1) * a.1⁻¹,
      (Subgroup.mem_normalizer_iff.mp a.2 _).mp
        ((Subgroup.mem_normalizer_iff''.mp a.2 h.1).mp h.2)⟩ : H) = h := Subtype.ext (by group)
  rw [hsub] at hEq; exact hEq.symm

private lemma conj_aut_of_compMulAut_smul_eq {H H₀ : Subgroup G} {L : Type*} [Group L]
    {φ φ' : EpiWithKer H H₀ L}
    {a : (Subgroup.normalizer (H₀ : Set G) ⊓ Subgroup.normalizer (H : Set G) : Subgroup G)}
    {γ : MulAut L} (hEq : compMulAutEpiWithKer γ (a • φ) = φ') (h : H) :
    γ.symm (φ'.toMonoidHom ⟨a.1 * h.1 * a.1⁻¹,
      (Subgroup.mem_normalizer_iff.mp a.2.2 h.1).mp h.2⟩) = φ.toMonoidHom h := by
  have h1 := congrArg (fun r : EpiWithKer H H₀ L ↦
    r.toMonoidHom ⟨a.1 * h.1 * a.1⁻¹, (Subgroup.mem_normalizer_iff.mp a.2.2 h.1).mp h.2⟩) hEq
  rw [← h1]; change γ.symm (γ (φ.toMonoidHom ⟨a.1⁻¹ * (a.1 * h.1 * a.1⁻¹) * a.1, _⟩)) = _
  rw [MulEquiv.symm_apply_apply]; congr 1; exact Subtype.ext (by group)
end EpiWithKerSingle

section EpiWithKerPair
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
/-- Left action of `(N(H₀) ∩ N(H)) × (N(K₀) ∩ N(K)) × Aut(L)` on
`EpiWithKer H H₀ L × EpiWithKer K K₀ L`. -/
instance instMulActionEpiWithKerPair (H H₀ : Subgroup G₁) (K K₀ : Subgroup G₂) (L : Type*)
    [Group L] :
    MulAction
      ((Subgroup.normalizer (H₀ : Set G₁) ⊓ Subgroup.normalizer (H : Set G₁) : Subgroup G₁) ×
       (Subgroup.normalizer (K₀ : Set G₂) ⊓ Subgroup.normalizer (K : Set G₂) : Subgroup G₂) ×
       MulAut L) (EpiWithKer H H₀ L × EpiWithKer K K₀ L) where
  smul g p := (compMulAutEpiWithKer g.2.2 (g.1 • p.1), compMulAutEpiWithKer g.2.2 (g.2.1 • p.2))
  one_smul p := Prod.ext (EpiWithKer.ext <| MonoidHom.ext fun h ↦ by
      change (1 : MulAut L) (((1 : _) • p.1).toMonoidHom h) = p.1.toMonoidHom h; simp)
    (EpiWithKer.ext <| MonoidHom.ext fun k ↦ by
      change (1 : MulAut L) (((1 : _) • p.2).toMonoidHom k) = p.2.toMonoidHom k; simp)
  mul_smul g₁ g₂ p := Prod.ext (EpiWithKer.ext <| MonoidHom.ext fun h ↦ by
      change (g₁.2.2 * g₂.2.2) (((g₁.1 * g₂.1) • p.1).toMonoidHom h) =
        g₁.2.2 (g₂.2.2 ((g₂.1 • p.1).toMonoidHom ⟨g₁.1.1⁻¹ * h.1 * g₁.1.1, _⟩)); rw [mul_smul]; rfl)
    (EpiWithKer.ext <| MonoidHom.ext fun k ↦ by
      change (g₁.2.2 * g₂.2.2) (((g₁.2.1 * g₂.2.1) • p.2).toMonoidHom k) =
        g₁.2.2 (g₂.2.2 ((g₂.2.1 • p.2).toMonoidHom ⟨g₁.2.1.1⁻¹ * k.1 * g₁.2.1.1, _⟩))
      rw [mul_smul]; rfl)

@[simp, grind =] theorem smul_epiWithKerPair_fst {H H₀ : Subgroup G₁} {K K₀ : Subgroup G₂}
    {L : Type*} [Group L]
    (g : (Subgroup.normalizer (H₀ : Set G₁) ⊓ Subgroup.normalizer (H : Set G₁) : Subgroup G₁) ×
      (Subgroup.normalizer (K₀ : Set G₂) ⊓ Subgroup.normalizer (K : Set G₂) : Subgroup G₂) ×
      MulAut L) (p : EpiWithKer H H₀ L × EpiWithKer K K₀ L) (h : H) :
    (g • p).1.toMonoidHom h = g.2.2 (p.1.toMonoidHom
      ⟨g.1.1⁻¹ * h.1 * g.1.1, (Subgroup.mem_normalizer_iff''.mp g.1.2.2 h.1).mp h.2⟩) := rfl

@[simp, grind =] theorem smul_epiWithKerPair_snd {H H₀ : Subgroup G₁} {K K₀ : Subgroup G₂}
    {L : Type*} [Group L]
    (g : (Subgroup.normalizer (H₀ : Set G₁) ⊓ Subgroup.normalizer (H : Set G₁) : Subgroup G₁) ×
      (Subgroup.normalizer (K₀ : Set G₂) ⊓ Subgroup.normalizer (K : Set G₂) : Subgroup G₂) ×
      MulAut L) (p : EpiWithKer H H₀ L × EpiWithKer K K₀ L) (k : K) :
    (g • p).2.toMonoidHom k = g.2.2 (p.2.toMonoidHom
      ⟨g.2.1.1⁻¹ * k.1 * g.2.1.1, (Subgroup.mem_normalizer_iff''.mp g.2.1.2.2 k.1).mp k.2⟩) := rfl

/-- Two fixed-kernel epimorphism pairs yield conjugate amalgamated subgroups iff they lie in the
same `(N(H₀) ∩ N(H)) × (N(K₀) ∩ N(K)) × Aut(L)`-orbit. -/
theorem isConjugate_amalgamated_epiWithKer_iff_mem_orbit
    {H H₀ : Subgroup G₁} {K K₀ : Subgroup G₂} {L : Type*} [Group L]
    (p q : EpiWithKer H H₀ L × EpiWithKer K K₀ L) :
    Subgroup.IsConjugate (amalgamated H K p.1.toMonoidHom p.2.toMonoidHom)
        (amalgamated H K q.1.toMonoidHom q.2.toMonoidHom) ↔
      q ∈ MulAction.orbit
        ((Subgroup.normalizer (H₀ : Set G₁) ⊓ Subgroup.normalizer (H : Set G₁) : Subgroup G₁) ×
         (Subgroup.normalizer (K₀ : Set G₂) ⊓ Subgroup.normalizer (K : Set G₂) : Subgroup G₂) ×
         MulAut L) p := by
  rw [isConjugate_amalgamated_same_factors_iff p.1.surjective p.2.surjective
    q.1.surjective q.2.surjective, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨a, b, α, hαφ, hαψ⟩ ↦
      ⟨(⟨a.1, mem_normalizer_ker_of_conj_aut hαφ, a.2⟩,
          ⟨b.1, mem_normalizer_ker_of_conj_aut hαψ, b.2⟩, α.symm),
        Prod.ext (compMulAut_smul_eq_of_conj_aut hαφ) (compMulAut_smul_eq_of_conj_aut hαψ)⟩,
    fun ⟨⟨a, b, γ⟩, hEq⟩ ↦ ⟨⟨a.1, a.2.2⟩, ⟨b.1, b.2.2⟩, γ.symm,
      conj_aut_of_compMulAut_smul_eq (congrArg Prod.fst hEq),
      conj_aut_of_compMulAut_smul_eq (congrArg Prod.snd hEq)⟩⟩

/-- Induced map from the `(N(H₀) ∩ N(H)) × (N(K₀) ∩ N(K)) × Aut(L)`-orbit quotient to
`OrbitType (G₁ × G₂)`. -/
def epiWithKerOrbitToOrbitType (H H₀ : Subgroup G₁) (K K₀ : Subgroup G₂) (L : Type*) [Group L] :
    MulAction.orbitRel.Quotient
      ((Subgroup.normalizer (H₀ : Set G₁) ⊓ Subgroup.normalizer (H : Set G₁) : Subgroup G₁) ×
       (Subgroup.normalizer (K₀ : Set G₂) ⊓ Subgroup.normalizer (K : Set G₂) : Subgroup G₂) ×
       MulAut L) (EpiWithKer H H₀ L × EpiWithKer K K₀ L) → OrbitType (G₁ × G₂) :=
  Quotient.lift (fun p ↦ OrbitType.mk (amalgamated H K p.1.toMonoidHom p.2.toMonoidHom))
    fun _ _ hrel ↦ OrbitType.mk_eq_mk_iff.mpr
      (Subgroup.isConjugate_symm ((isConjugate_amalgamated_epiWithKer_iff_mem_orbit _ _).mpr hrel))

@[simp, grind =] theorem epiWithKerOrbitToOrbitType_mk (H H₀ : Subgroup G₁) (K K₀ : Subgroup G₂)
    {L : Type*} [Group L] (p : EpiWithKer H H₀ L × EpiWithKer K K₀ L) :
    epiWithKerOrbitToOrbitType H H₀ K K₀ L (Quotient.mk'' p) =
      OrbitType.mk (amalgamated H K p.1.toMonoidHom p.2.toMonoidHom) := rfl

/-- The orbit-to-conjugacy-class map `Subgroup.epiWithKerOrbitToOrbitType` is injective. -/
theorem epiWithKerOrbitToOrbitType_injective (H H₀ : Subgroup G₁) (K K₀ : Subgroup G₂)
    (L : Type*) [Group L] : Function.Injective (epiWithKerOrbitToOrbitType H H₀ K K₀ L) :=
  fun x y hxy ↦ Quotient.inductionOn₂' x y (fun p q hEq ↦ by
    rw [epiWithKerOrbitToOrbitType_mk, epiWithKerOrbitToOrbitType_mk, OrbitType.mk_eq_mk_iff] at hEq
    exact Quotient.sound' ((isConjugate_amalgamated_epiWithKer_iff_mem_orbit q p).mp
      (Subgroup.isConjugate_symm hEq))) hxy
end EpiWithKerPair

/-! ### 5. Folded Twisted Subgroups -/

section FoldedTwisted
variable {Γ A : Type*} [Group Γ] [CommGroup A]
/-- The `φ`-twisted `l`-folded subgroup `K^{φ, l} = {(γ, z) ∈ K × A | φ(γ) = z ^ l}`. -/
def foldedTwisted (K : Subgroup Γ) (φ : K →* A) (l : ℕ) : Subgroup (Γ × A) :=
  amalgamated K ⊤ φ ((powMonoidHom l).comp (⊤ : Subgroup A).subtype)

/-- Definitional unfolding of `Subgroup.foldedTwisted`. -/
theorem foldedTwisted_def (K : Subgroup Γ) (φ : K →* A) (l : ℕ) :
    foldedTwisted K φ l = amalgamated K ⊤ φ ((powMonoidHom l).comp (⊤ : Subgroup A).subtype) := rfl

@[simp, grind =] theorem mem_foldedTwisted_iff {K : Subgroup Γ} {φ : K →* A} {l : ℕ} {p : Γ × A} :
    p ∈ foldedTwisted K φ l ↔ ∃ hk : p.1 ∈ K, φ ⟨p.1, hk⟩ = p.2 ^ l := by simp [foldedTwisted_def]

/-- Bridge expressing `foldedTwisted K φ l` as an amalgamated subgroup over `φ.range`. -/
theorem foldedTwisted_eq_amalgamated_range (K : Subgroup Γ) (φ : K →* A) (l : ℕ) :
    foldedTwisted K φ l =
      amalgamated K (φ.range.comap (powMonoidHom l : A →* A)) φ.rangeRestrict
        { toFun := fun a ↦ ⟨a.1 ^ l, a.2⟩, map_one' := Subtype.ext (one_pow l)
          map_mul' := fun x y ↦ Subtype.ext (mul_pow x.1 y.1 l) } := by
  ext ⟨γ, z⟩; simp only [mem_foldedTwisted_iff, mem_amalgamated_iff, mem_comap, powMonoidHom_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff, MonoidHom.coe_rangeRestrict]
  exact ⟨fun ⟨hk, hEq⟩ ↦ ⟨hk, ⟨⟨γ, hk⟩, hEq⟩, hEq⟩, fun ⟨hk, _, hEq⟩ ↦ ⟨hk, hEq⟩⟩

@[simp] theorem goursatFst_foldedTwisted (K : Subgroup Γ) (φ : K →* A) (l : ℕ) :
    (foldedTwisted K φ l).goursatFst = φ.ker.map K.subtype := goursatFst_amalgamated K ⊤ φ _

@[simp] theorem goursatSnd_foldedTwisted (K : Subgroup Γ) (φ : K →* A) (l : ℕ) :
    (foldedTwisted K φ l).goursatSnd = (powMonoidHom l : A →* A).ker := by
  ext z; rw [mem_goursatSnd, mem_foldedTwisted_iff, MonoidHom.mem_ker, powMonoidHom_apply]
  exact ⟨fun ⟨_, hEq⟩ ↦ hEq.symm.trans (map_one φ), fun hz ↦ ⟨K.one_mem, (map_one φ).trans hz.symm⟩⟩

/-- When `powMonoidHom l` is surjective, the first projection of `foldedTwisted K φ l` is `K`. -/
theorem map_fst_foldedTwisted_of_surjective {K : Subgroup Γ} {φ : K →* A} {l : ℕ}
    (hl : Function.Surjective (powMonoidHom l : A →* A)) :
    (foldedTwisted K φ l).map (MonoidHom.fst Γ A) = K :=
  map_fst_amalgamated_of_surjective fun a ↦ let ⟨z, hz⟩ := hl a; ⟨⟨z, trivial⟩, hz⟩

theorem mem_foldedTwisted_one_iff {K : Subgroup Γ} {φ : K →* A} {p : Γ × A} :
    p ∈ foldedTwisted K φ 1 ↔ ∃ hk : p.1 ∈ K, φ ⟨p.1, hk⟩ = p.2 := by simp [mem_foldedTwisted_iff]

@[simp] theorem foldedTwisted_one_hom (K : Subgroup Γ) (l : ℕ) :
    foldedTwisted K (1 : K →* A) l = K.prod (powMonoidHom l : A →* A).ker := by
  ext ⟨γ, z⟩; simp [Subgroup.mem_prod, eq_comm]

theorem foldedTwisted_one_hom_one (K : Subgroup Γ) :
    foldedTwisted K (1 : K →* A) 1 = K.prod ⊥ := by ext ⟨γ, z⟩; simp [Subgroup.mem_prod]

/-- When `powMonoidHom l` is surjective, `|foldedTwisted K φ l| = |K| · |ker (powMonoidHom l)|`. -/
theorem natCard_foldedTwisted_of_surjective {K : Subgroup Γ} {φ : K →* A} {l : ℕ}
    (hl : Function.Surjective (powMonoidHom l : A →* A)) :
    Nat.card (foldedTwisted K φ l) = Nat.card K * Nat.card (powMonoidHom l : A →* A).ker := by
  let ψl : (φ.range.comap (powMonoidHom l : A →* A) : Subgroup A) →* φ.range :=
    { toFun := fun a ↦ ⟨a.1 ^ l, a.2⟩, map_one' := Subtype.ext (one_pow l)
      map_mul' := fun x y ↦ Subtype.ext (mul_pow x.1 y.1 l) }
  have hψl : Function.Surjective ψl := fun ⟨y, hy⟩ ↦
    let ⟨z, hz⟩ := hl y; ⟨⟨z, by simpa [powMonoidHom_apply, hz] using hy⟩, Subtype.ext hz⟩
  have hker_ψl : Nat.card ψl.ker = Nat.card (powMonoidHom l : A →* A).ker := Nat.card_congr
    { toFun := fun ⟨⟨a, _⟩, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨⟨a, by change a ^ l ∈ φ.range; rw [show a ^ l = 1 from ha]; exact φ.range.one_mem⟩,
          Subtype.ext ha⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hK : Nat.card K = Nat.card φ.ker * Nat.card φ.range := by
    have hcard := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at hcard; exact hcard.symm
  rw [foldedTwisted_eq_amalgamated_range, natCard_amalgamated φ.rangeRestrict_surjective hψl,
    Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ φ.ker)) fun _ ↦ by simp), hker_ψl, ← hK]
end FoldedTwisted

/-! ### 6. Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses
/-- Sharpness counterexample: an outer automorphism `α : MulAut L` cannot be omitted from
same-factor conjugacy. On `Multiplicative (ZMod 3)`, `id` and `inv` on `⊤` share kernel `⊥` and
yield the same amalgamated subgroup, yet no normalizer conjugation equates `id` with `inv`. -/
theorem not_isConjugate_amalgamated_without_aut :
    ∃ (G : Type) (_ : Group G) (H K : Subgroup G) (φ φ' : H →* G) (ψ ψ' : K →* G),
      Function.Surjective φ ∧ Function.Surjective ψ ∧
      Function.Surjective φ' ∧ Function.Surjective ψ' ∧
      φ.ker = φ'.ker ∧ ψ.ker = ψ'.ker ∧
      Subgroup.IsConjugate (amalgamated H K φ ψ) (amalgamated H K φ' ψ') ∧
      ¬ ∃ (a : Subgroup.normalizer (H : Set G)) (b : Subgroup.normalizer (K : Set G)),
          (∀ h : H, φ' ⟨a.1 * h.1 * a.1⁻¹, (Subgroup.mem_normalizer_iff.mp a.2 h.1).mp h.2⟩ =
            φ h) ∧
          (∀ k : K, ψ' ⟨b.1 * k.1 * b.1⁻¹, (Subgroup.mem_normalizer_iff.mp b.2 k.1).mp k.2⟩ =
            ψ k) := by
  let G := Multiplicative (ZMod 3)
  let φ : (⊤ : Subgroup G) →* G := (⊤ : Subgroup G).subtype
  let φ' : (⊤ : Subgroup G) →* G := (MulEquiv.inv G).toMonoidHom.comp (⊤ : Subgroup G).subtype
  refine ⟨G, inferInstance, ⊤, ⊤, φ, φ', φ, φ', fun g ↦ ⟨⟨g, trivial⟩, rfl⟩,
    fun g ↦ ⟨⟨g, trivial⟩, rfl⟩, fun g ↦ ⟨⟨g⁻¹, trivial⟩, by simp [φ']⟩,
    fun g ↦ ⟨⟨g⁻¹, trivial⟩, by simp [φ']⟩, by ext ⟨x, _⟩; simp [φ, φ'],
    by ext ⟨x, _⟩; simp [φ, φ'],
    (amalgamated_comp_mulAut ⊤ ⊤ φ φ (MulEquiv.inv G)).symm ▸ Subgroup.isConjugate_refl _, ?_⟩
  rintro ⟨a, -, hconj, -⟩
  have h1 := hconj ⟨Multiplicative.ofAdd (1 : ZMod 3), trivial⟩
  have hcomm : a.1 * Multiplicative.ofAdd (1 : ZMod 3) * a.1⁻¹ =
      Multiplicative.ofAdd (1 : ZMod 3) := by rw [mul_comm a.1, mul_assoc, mul_inv_cancel, mul_one]
  simp only [φ, φ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.inv_apply,
    coe_subtype, hcomm] at h1
  have hadd := congrArg Multiplicative.toAdd h1
  simp only [toAdd_ofAdd] at hadd; exact (by decide : (-(1 : ZMod 3)) ≠ 1) hadd

private theorem permSignTop_surjective :
    Function.Surjective (Equiv.Perm.sign.domRestrict (⊤ : Subgroup (Equiv.Perm (Fin 3)))) := by
  intro u; rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨⟨Equiv.swap 0 1, trivial⟩, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)⟩

/-- Positive non-abelian membership witness in `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`. -/
theorem amalgamated_sign_perm_fin3_mem :
    (Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 1) ∈
      amalgamated (⊤ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))
        (Equiv.Perm.sign.domRestrict ⊤) (Equiv.Perm.sign.domRestrict ⊤) := ⟨trivial, trivial, rfl⟩

/-- Negative non-abelian membership witness in `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`. -/
theorem amalgamated_sign_perm_fin3_notMem :
    (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3))) ∉
      amalgamated (⊤ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))
        (Equiv.Perm.sign.domRestrict ⊤) (Equiv.Perm.sign.domRestrict ⊤) := by
  rintro ⟨_, _, hEq⟩
  change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) =
    Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) at hEq
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), map_one] at hEq
  exact (by decide : (-1 : ℤˣ) ≠ 1) hEq

/-- Non-abelian cardinality witness: the sign-amalgamated subgroup of `S₃ × S₃` has order 18. -/
theorem natCard_amalgamated_sign_perm_fin3 :
    Nat.card (amalgamated (⊤ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))
      (Equiv.Perm.sign.domRestrict ⊤) (Equiv.Perm.sign.domRestrict ⊤)) = 18 := by
  rw [natCard_amalgamated permSignTop_surjective permSignTop_surjective]
  have hker : Nat.card (Equiv.Perm.sign.domRestrict
      (⊤ : Subgroup (Equiv.Perm (Fin 3)))).ker = 3 := by
    have hcard := Subgroup.card_mul_index
      (Equiv.Perm.sign.domRestrict (⊤ : Subgroup (Equiv.Perm (Fin 3)))).ker
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      permSignTop_surjective).toEquiv, Nat.card_congr (Subgroup.topEquiv
        (G := Equiv.Perm (Fin 3))).toEquiv, Nat.card_eq_fintype_card (α := ℤˣ),
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3)),
      show Fintype.card ℤˣ = 2 by decide, show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide]
      at hcard
    omega
  rw [hker, show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide]

/-- Non-conjugacy witness: the sign-amalgamated subgroup of `S₃ × S₃` is not conjugate to `⊤`. -/
theorem not_isConjugate_amalgamated_sign_perm_fin3_top :
    ¬ Subgroup.IsConjugate
        (amalgamated (⊤ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))
          (Equiv.Perm.sign.domRestrict ⊤) (Equiv.Perm.sign.domRestrict ⊤)) ⊤ := by
  intro hconj; have hcard := hconj.card_eq; rw [natCard_amalgamated_sign_perm_fin3] at hcard
  have htop : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))) = 36 := by
    rw [Nat.card_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))).toEquiv,
      Nat.card_prod, Nat.card_eq_fintype_card]; decide
  omega

/-- Sign homomorphism from `⊤ ≤ S₃` into the order-2 subgroup of `Multiplicative (ZMod 4)`. -/
def permSignToZMod4 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* Multiplicative (ZMod 4) where
  toFun σ := if Equiv.Perm.sign σ.1 = 1 then 1 else Multiplicative.ofAdd (2 : ZMod 4)
  map_one' := by simp
  map_mul' x y := by
    change (if Equiv.Perm.sign (x.1 * y.1) = 1 then (1 : Multiplicative (ZMod 4))
      else Multiplicative.ofAdd (2 : ZMod 4)) =
      (if Equiv.Perm.sign x.1 = 1 then 1 else Multiplicative.ofAdd 2) *
      (if Equiv.Perm.sign y.1 = 1 then 1 else Multiplicative.ofAdd 2)
    rw [map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign x.1) with hx | hx <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign y.1) with hy | hy <;>
      simp only [hx, hy, mul_one, one_mul, ↓reduceIte,
        show ((-1 : ℤˣ) * -1 = 1) from by decide, show ((-1 : ℤˣ) ≠ 1) from by decide]
    change (1 : Multiplicative (ZMod 4)) = Multiplicative.ofAdd (2 + 2 : ZMod 4); decide

/-- Positive witness for `Subgroup.foldedTwisted` in `S₃ × C₄` with folding order `2`. -/
theorem foldedTwisted_sign_zmod4_mem :
    (Equiv.swap (0 : Fin 3) 1, Multiplicative.ofAdd (1 : ZMod 4)) ∈
      foldedTwisted (⊤ : Subgroup (Equiv.Perm (Fin 3))) permSignToZMod4 2 := by
  refine ⟨trivial, trivial, ?_⟩
  change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 then (1 : Multiplicative (ZMod 4))
    else Multiplicative.ofAdd (2 : ZMod 4)) = (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]; decide

/-- Negative witness for `Subgroup.foldedTwisted` in `S₃ × C₄` with folding order `2`. -/
theorem foldedTwisted_sign_zmod4_notMem :
    (Equiv.swap (0 : Fin 3) 1, (1 : Multiplicative (ZMod 4))) ∉
      foldedTwisted (⊤ : Subgroup (Equiv.Perm (Fin 3))) permSignToZMod4 2 := by
  rintro ⟨_, _, hEq⟩
  change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 then (1 : Multiplicative (ZMod 4))
    else Multiplicative.ofAdd (2 : ZMod 4)) = (1 : Multiplicative (ZMod 4)) ^ 2 at hEq
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hEq
  exact (by decide : (if (-1 : ℤˣ) = 1 then (1 : Multiplicative (ZMod 4))
    else Multiplicative.ofAdd (2 : ZMod 4)) ≠ (1 : Multiplicative (ZMod 4)) ^ 2) hEq
end Witnesses
end Subgroup
