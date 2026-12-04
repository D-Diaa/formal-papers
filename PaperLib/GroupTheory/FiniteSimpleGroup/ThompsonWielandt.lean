module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.Atoms

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.GroupTheory.Sylow

/-!
# The Thompson–Wielandt Theorem for Finite Amalgams

This module proves the pure finite-group-theoretic Thompson–Wielandt theorem
(Thompson 1970, Wielandt 1971, Weiss 1979, Fan 1986, van Bon 2007): given a finite group $G$
with subgroups $G_1, G_2$ whose intersection $B = G_1 \cap G_2$ is maximal in $G_2$, normal
subgroups $N_i \trianglelefteq G_i$ contained in $B$ with $N_2$ the core of $B$ in $G_2$, a
conjugating element $g \in G$ mapping $G_1$ to $G_2$ and normalizing $K = N_1 \cap N_2$, and no
nontrivial subgroup of $B$ normal in both $G_1$ and $G_2$, the intersection $K = N_1 \cap N_2$ is
a $p$-group for some prime $p$.

## Main declarations

- `Subgroup.thompson_wielandt_isPGroup`: pure finite-group-theoretic Thompson–Wielandt theorem.
-/

@[expose] public section

namespace Subgroup

section ThompsonWielandtHelpers

variable {G : Type*} [Group G]

/-! ### 1. Basic normalizer, conjugation, sup-factorization, and coatom helpers -/

private lemma map_subtype_subgroupOf_eq {C K : Subgroup G} (hCK : C ≤ K) :
    (C.subgroupOf K).map K.subtype = C := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hCK hx⟩, hx, rfl⟩⟩

private lemma exists_mul_of_mem_sup_of_normal {H₁ H₂ : Subgroup G}
    (hnorm : H₂ ≤ Subgroup.normalizer (H₁ : Set G)) {x : G} (hx : x ∈ H₁ ⊔ H₂) :
    ∃ a ∈ H₁, ∃ b ∈ H₂, x = a * b := by
  let S : Subgroup G :=
    { carrier := {y : G | ∃ a ∈ H₁, ∃ b ∈ H₂, y = a * b}
      one_mem' := ⟨1, H₁.one_mem, 1, H₂.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        have hb₁a₂ : b₁ * a₂ * b₁⁻¹ ∈ H₁ :=
          (Subgroup.le_normalizer_iff.mp hnorm) b₁ hb₁ a₂ ha₂
        refine ⟨a₁ * (b₁ * a₂ * b₁⁻¹), H₁.mul_mem ha₁ hb₁a₂,
          b₁ * b₂, H₂.mul_mem hb₁ hb₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hba : b⁻¹ * a⁻¹ * b ∈ H₁ := by
          have := (Subgroup.le_normalizer_iff.mp hnorm) b⁻¹ (H₂.inv_mem hb)
            a⁻¹ (H₁.inv_mem ha)
          simpa only [inv_inv] using this
        refine ⟨b⁻¹ * a⁻¹ * b, hba, b⁻¹, H₂.inv_mem hb, ?_⟩
        group }
  have hle : H₁ ⊔ H₂ ≤ S := sup_le
    (fun a ha ↦ ⟨a, ha, 1, H₂.one_mem, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, H₁.one_mem, b, hb, (one_mul b).symm⟩)
  exact hle hx

private lemma map_conj_inv_eq {H H' : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom = H') :
    H'.map (MulAut.conj g⁻¹).toMonoidHom = H := by
  rw [← h, Subgroup.map_map]
  have hc : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext x; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MonoidHom.id_apply]; group
  rw [hc, Subgroup.map_id]

private lemma map_conj_one_eq (H : Subgroup G) :
    H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  have hc : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by
    ext x; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one,
      MonoidHom.id_apply]
  rw [hc, Subgroup.map_id]

private def conjSubgroupMulAut {K : Subgroup G} {g : G}
    (hg : K.map (MulAut.conj g).toMonoidHom = K) : MulAut K where
  toFun x := ⟨g * x.1 * g⁻¹, by
    have hm : g * x.1 * g⁻¹ ∈ K.map (MulAut.conj g).toMonoidHom := ⟨x.1, x.2, rfl⟩
    rwa [hg] at hm⟩
  invFun x := ⟨g⁻¹ * x.1 * g, by
    have hg' : K.map (MulAut.conj g⁻¹).toMonoidHom = K := map_conj_inv_eq hg
    have hm : g⁻¹ * x.1 * g⁻¹⁻¹ ∈ K.map (MulAut.conj g⁻¹).toMonoidHom :=
      ⟨x.1, x.2, rfl⟩
    rw [hg', inv_inv] at hm
    exact hm⟩
  left_inv x := Subtype.ext (by group)
  right_inv x := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

private lemma map_conj_eq_of_characteristic {C K : Subgroup G} (hCK : C ≤ K)
    (hChar : (C.subgroupOf K).Characteristic) {g : G}
    (hg : K.map (MulAut.conj g).toMonoidHom = K) :
    C.map (MulAut.conj g).toMonoidHom = C := by
  let φ : MulAut K := conjSubgroupMulAut hg
  have hmap : (C.subgroupOf K).map φ.toMonoidHom = C.subgroupOf K :=
    (Subgroup.characteristic_iff_map_eq.mp hChar) φ
  have hcomp : K.subtype.comp φ.toMonoidHom = (MulAut.conj g).toMonoidHom.comp K.subtype := by
    ext x; rfl
  have hpush : (C.subgroupOf K).map K.subtype = C := map_subtype_subgroupOf_eq hCK
  calc C.map (MulAut.conj g).toMonoidHom
      = ((C.subgroupOf K).map K.subtype).map (MulAut.conj g).toMonoidHom := by rw [hpush]
    _ = (C.subgroupOf K).map ((MulAut.conj g).toMonoidHom.comp K.subtype) := Subgroup.map_map _ _ _
    _ = (C.subgroupOf K).map (K.subtype.comp φ.toMonoidHom) := by rw [← hcomp]
    _ = ((C.subgroupOf K).map φ.toMonoidHom).map K.subtype := (Subgroup.map_map _ _ _).symm
    _ = (C.subgroupOf K).map K.subtype := by rw [hmap]
    _ = C := hpush

private lemma le_normalizer_of_characteristic {C K H : Subgroup G} (hCK : C ≤ K)
    (hChar : (C.subgroupOf K).Characteristic) (hHK : H ≤ Subgroup.normalizer (K : Set G)) :
    H ≤ Subgroup.normalizer (C : Set G) := fun _ hh ↦
  Subgroup.mem_normalizer_iff_map_conj_eq.mpr <|
    map_conj_eq_of_characteristic hCK hChar <|
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hHK hh)

private lemma sup_eq_of_isCoatom {B M G₀ : Subgroup G} (hB : B ≤ G₀) (hM : M ≤ G₀)
    (hcoat : IsCoatom (B.subgroupOf G₀)) (hnot : ¬ M ≤ B) :
    B ⊔ M = G₀ := by
  have hlt : B.subgroupOf G₀ < (B ⊔ M).subgroupOf G₀ := by
    refine lt_of_le_of_ne (Subgroup.subgroupOf_mono G₀ le_sup_left)
      fun hEq ↦ hnot fun m hm ↦ ?_
    have hm1 : (⟨m, hM hm⟩ : G₀) ∈ (B ⊔ M).subgroupOf G₀ := Subgroup.mem_sup_right hm
    rw [← hEq] at hm1
    exact hm1
  have htop : (B ⊔ M).subgroupOf G₀ = ⊤ := hcoat.2 _ hlt
  refine le_antisymm (sup_le hB hM) fun x hx ↦ ?_
  have hx' : (⟨x, hx⟩ : G₀) ∈ (B ⊔ M).subgroupOf G₀ := htop ▸ Subgroup.mem_top _
  exact hx'

private lemma le_normalizer_centralizer {H K : Subgroup G}
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) :
    H ≤ Subgroup.normalizer (Subgroup.centralizer (K : Set G) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro h hh c hc
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro k hk
  have hk' : h⁻¹ * k * h ∈ K := by
    have := (Subgroup.le_normalizer_iff.mp hHK) h⁻¹ (H.inv_mem hh) k hk
    rwa [inv_inv] at this
  have hcomm := hc (h⁻¹ * k * h) hk'
  calc k * (h * c * h⁻¹)
      = h * ((h⁻¹ * k * h) * c) * h⁻¹ := by group
    _ = h * (c * (h⁻¹ * k * h)) * h⁻¹ := by rw [hcomm]
    _ = h * c * h⁻¹ * k := by group

private lemma comm_of_inf_eq_bot_of_normal {A B H : Subgroup G}
    (hAH : A ≤ H) (hBH : B ≤ H)
    (hAn : H ≤ Subgroup.normalizer (A : Set G))
    (hBn : H ≤ Subgroup.normalizer (B : Set G))
    (hinf : A ⊓ B = ⊥) {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    a * b = b * a := by
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have hba : b * a⁻¹ * b⁻¹ ∈ A :=
      (Subgroup.le_normalizer_iff.mp hAn) b (hBH hb) a⁻¹ (A.inv_mem ha)
    have hmul := A.mul_mem ha hba
    rwa [show a * (b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ by group] at hmul
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B :=
    B.mul_mem ((Subgroup.le_normalizer_iff.mp hBn) a (hAH ha) b hb) (B.inv_mem hb)
  have hbot : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨h1, h2⟩)
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [hbot]
    _ = b * a := one_mul _

/-! ### 2. The `p`-core $O_p(H)$ and Frattini factorization -/

private def twPCore (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ IsPGroup p N}

private lemma isPGroup_twPCore (p : ℕ) (H : Type*) [Group H] :
    IsPGroup p (twPCore p H) :=
  Sylow.sSup_of_normal _ (fun _ h ↦ h.2) (fun _ h ↦ h.1)

private lemma characteristic_twPCore (p : ℕ) (H : Type*) [Group H] :
    (twPCore p H).Characteristic := by
  refine Subgroup.characteristic_iff_map_le.mpr fun e ↦ ?_
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N ⟨hN, hP⟩ ↦ ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_sSup ⟨hN.map e.toMonoidHom e.surjective, hP.map e.toMonoidHom⟩

private def twPCoreIn (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (twPCore p H).map H.subtype

private lemma twPCoreIn_le (p : ℕ) (H : Subgroup G) : twPCoreIn p H ≤ H := by
  rintro _ ⟨x, _, rfl⟩; exact x.2

private lemma subgroupOf_twPCoreIn (p : ℕ) (H : Subgroup G) :
    (twPCoreIn p H).subgroupOf H = twPCore p H := by
  ext x; simp only [twPCoreIn, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
    Subtype.coe_inj, exists_eq_right]

private lemma isPGroup_twPCoreIn (p : ℕ) (H : Subgroup G) :
    IsPGroup p (twPCoreIn p H) :=
  (isPGroup_twPCore p H).map H.subtype

private lemma characteristic_subgroupOf_twPCoreIn (p : ℕ) (H : Subgroup G) :
    ((twPCoreIn p H).subgroupOf H).Characteristic := by
  rw [subgroupOf_twPCoreIn]; exact characteristic_twPCore p H

private lemma le_twPCoreIn {p : ℕ} {A H : Subgroup G} (hAH : A ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (A : Set G)) (hP : IsPGroup p A) :
    A ≤ twPCoreIn p H := by
  have hN : (A.subgroupOf H).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hAH).mpr hnorm
  have hP' : IsPGroup p (A.subgroupOf H) := hP.comap_subtype
  have hle : A.subgroupOf H ≤ twPCore p H := le_sSup ⟨hN, hP'⟩
  intro a ha
  exact ⟨⟨a, hAH ha⟩, hle ha, rfl⟩

private lemma inf_le_normalizer_inf_of_le {G₁ G₂ N₁ N₂ : Subgroup G}
    (hN₁_norm : G₁ ≤ Subgroup.normalizer (N₁ : Set G))
    (hN₂_norm : G₂ ≤ Subgroup.normalizer (N₂ : Set G)) :
    G₁ ⊓ G₂ ≤ Subgroup.normalizer ((N₁ ⊓ N₂ : Subgroup G) : Set G) :=
  (le_inf (inf_le_left.trans hN₁_norm) (inf_le_right.trans hN₂_norm)).trans
    Subgroup.inf_normalizer_le_normalizer_inf

private lemma mem_sylow_smul_iff {H : Type*} [Group H] {q : ℕ} (g x : H) (Q : Sylow q H) :
    x ∈ ((g • Q : Sylow q H) : Subgroup H) ↔ g⁻¹ * x * g ∈ (Q : Subgroup H) := by
  change x ∈ (↑(g • Q) : Set H) ↔ _
  rw [Sylow.coe_smul, Set.mem_smul_set_iff_inv_smul_mem]
  have h : (MulAut.conj g)⁻¹ • x = g⁻¹ * x * g := by
    rw [← map_inv MulAut.conj g, MulAut.smul_def, MulAut.conj_apply, inv_inv]
  rw [h]
  rfl

private lemma exists_mul_mem_normalizer_of_sylow [Finite G] {q : ℕ} [Fact q.Prime]
    {M H : Subgroup G} (hMH : M ≤ H) (hnorm : H ≤ Subgroup.normalizer (M : Set G))
    (Q : Sylow q M) {h : G} (hh : h ∈ H) :
    ∃ m ∈ M, ∃ y ∈ H ⊓
      Subgroup.normalizer (((Q : Subgroup M).map M.subtype : Subgroup G) : Set G),
      h = m * y := by
  have hconj : M.map (MulAut.conj h).toMonoidHom = M :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm hh)
  let φ : MulAut M := conjSubgroupMulAut hconj
  let P' : Sylow q M := Q.mapSurjective (f := φ.toMonoidHom) φ.surjective
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M Q P'
  refine ⟨m.1, m.2, m.1⁻¹ * h, ⟨H.mul_mem (H.inv_mem (hMH m.2)) hh, ?_⟩, by group⟩
  change m.1⁻¹ * h ∈
    Subgroup.normalizer (((Q : Subgroup M).map M.subtype : Subgroup G) : Set G)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hQeq : ∀ x : M,
      (m * x * m⁻¹) ∈ (P' : Subgroup M) ↔ x ∈ (Q : Subgroup M) := fun x ↦ by
    have hsmul : (m • Q : Sylow q M) = P' := hm
    rw [← hsmul, mem_sylow_smul_iff]
    have hsimp : m⁻¹ * (m * x * m⁻¹) * m = x := by group
    rw [hsimp]
  have hP'eq : ∀ z : M, z ∈ (P' : Subgroup M) ↔ φ.symm z ∈ (Q : Subgroup M) := fun z ↦ by
    change z ∈ (Q : Subgroup M).map φ.toMonoidHom ↔ _
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨a, ha, haz⟩ ↦ by rw [← haz, φ.symm_apply_apply]; exact ha,
      fun hz ↦ ⟨φ.symm z, hz, φ.apply_symm_apply z⟩⟩
  ext z
  simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨x, hxQ, rfl⟩, rfl⟩
    have hmemM : m.1⁻¹ * h * x.1 * (m.1⁻¹ * h)⁻¹ ∈ M := by
      have hm1 : h * x.1 * h⁻¹ ∈ M := (φ x).2
      have hm2 : m.1⁻¹ * (h * x.1 * h⁻¹) * m.1 ∈ M :=
        M.mul_mem (M.mul_mem (M.inv_mem m.2) hm1) m.2
      have hEq :
          m.1⁻¹ * (h * x.1 * h⁻¹) * m.1 = m.1⁻¹ * h * x.1 * (m.1⁻¹ * h)⁻¹ := by group
      rwa [hEq] at hm2
    refine ⟨⟨m.1⁻¹ * h * x.1 * (m.1⁻¹ * h)⁻¹, hmemM⟩, ?_, rfl⟩
    have hφx : φ x ∈ (P' : Subgroup M) :=
      (hP'eq (φ x)).mpr (by rw [φ.symm_apply_apply]; exact hxQ)
    have hconj_m : m⁻¹ * (φ x) * m ∈ (Q : Subgroup M) := by
      have h1 := (hQeq (m⁻¹ * φ x * m)).mp
      have h2 : m * (m⁻¹ * φ x * m) * m⁻¹ = φ x := by group
      rw [h2] at h1
      exact h1 hφx
    have heq : (⟨m.1⁻¹ * h * x.1 * (m.1⁻¹ * h)⁻¹, hmemM⟩ : M) = m⁻¹ * φ x * m :=
      Subtype.ext (by change _ = m.1⁻¹ * (h * x.1 * h⁻¹) * m.1; group)
    rwa [heq]
  · rintro ⟨z, hzQ, rfl⟩
    have hmz : m * z * m⁻¹ ∈ (P' : Subgroup M) := (hQeq z).mpr hzQ
    let x : M := φ.symm (m * z * m⁻¹)
    have hxQ : x ∈ (Q : Subgroup M) := (hP'eq _).mp hmz
    refine ⟨x.1, ⟨x, hxQ, rfl⟩, ?_⟩
    have hφx : h * x.1 * h⁻¹ = m.1 * z.1 * m.1⁻¹ :=
      congrArg Subtype.val (φ.apply_symm_apply _)
    calc (m.1⁻¹ * h) * x.1 * (m.1⁻¹ * h)⁻¹
        = m.1⁻¹ * (h * x.1 * h⁻¹) * m.1 := by group
      _ = m.1⁻¹ * (m.1 * z.1 * m.1⁻¹) * m.1 := by rw [hφx]
      _ = z.1 := by group

private lemma sylow_of_sup_coprime [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {P₀ Q₂ : Subgroup G} (hP₀ : IsPGroup p P₀) (hQ₂ : IsPGroup q Q₂)
    (hnorm : Q₂ ≤ Subgroup.normalizer (P₀ : Set G)) :
    ¬ q ∣ (Q₂.subgroupOf (P₀ ⊔ Q₂)).index := by
  let M := P₀ ⊔ Q₂
  have hP₀_le : P₀ ≤ M := le_sup_left
  have hdisj : Disjoint P₀ Q₂ := IsPGroup.disjoint_of_ne p q hpq P₀ Q₂ hP₀ hQ₂
  let f : P₀ → M ⧸ (Q₂.subgroupOf M) := fun a ↦ QuotientGroup.mk ⟨a.1, hP₀_le a.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a₁ a₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · rw [QuotientGroup.eq] at hEq
      have hmemQ : a₁.1⁻¹ * a₂.1 ∈ Q₂ := hEq
      have hmemP : a₁.1⁻¹ * a₂.1 ∈ P₀ := P₀.mul_mem (P₀.inv_mem a₁.2) a₂.2
      have h1 : a₁.1⁻¹ * a₂.1 = 1 :=
        Subgroup.mem_bot.mp (hdisj.eq_bot ▸ (⟨hmemP, hmemQ⟩ : _ ∈ P₀ ⊓ Q₂))
      exact Subtype.ext (inv_mul_eq_one.mp h1)
    · obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_normal hnorm hm
      refine ⟨⟨a, ha⟩, ?_⟩
      change QuotientGroup.mk (⟨a, hP₀_le ha⟩ : M) = QuotientGroup.mk ⟨a * b, hm⟩
      rw [QuotientGroup.eq]
      change a⁻¹ * (a * b) ∈ Q₂
      simpa only [inv_mul_cancel_left] using hb
  have hcard : (Q₂.subgroupOf M).index = Nat.card P₀ := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [hcard]
  obtain ⟨k, hk⟩ := hP₀.exists_card_eq
  rw [hk]
  intro hdvd
  have hdvd' : q ∣ p := (Fact.out : q.Prime).dvd_of_dvd_pow hdvd
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp hdvd').symm

/-! ### 3. Semisimple subgroups (finite joins of pairwise-commuting nonabelian simple subgroups) -/

private def IsSemisimple (E : Subgroup G) : Prop :=
  ∃ S : Finset (Subgroup G),
    (∀ T ∈ S, Group.IsNonabelianSimple T) ∧
    (∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ →
      ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x) ∧
    E = S.sup id

private lemma isSemisimple_bot : IsSemisimple (⊥ : Subgroup G) :=
  ⟨∅, by simp, by simp, rfl⟩

private lemma sup_finset_le_normalizer {S : Finset (Subgroup G)}
    (hComm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ →
      ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x)
    {T : Subgroup G} (hT : T ∈ S) :
    S.sup id ≤ Subgroup.normalizer (T : Set G) := by
  refine Finset.sup_le fun U hU ↦ ?_
  by_cases hUT : U = T
  · exact hUT ▸ Subgroup.le_normalizer
  · have hUC : U ≤ Subgroup.centralizer (T : Set G) := fun u hu ↦
      Subgroup.mem_centralizer_iff.mpr fun t ht ↦ (hComm U hU T hT hUT u hu t ht).symm
    exact hUC.trans (Subgroup.centralizer_le_normalizer _)

private lemma sup_finset_center_eq_bot (S : Finset (Subgroup G))
    (hSimp : ∀ T ∈ S, Group.IsNonabelianSimple T)
    (hComm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ →
      ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x) :
    ∀ z ∈ S.sup id, (∀ w ∈ S.sup id, w * z = z * w) → z = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro z hz _
    exact Subgroup.mem_bot.mp hz
  | @insert T S' hT ih =>
    have hSimp' : ∀ U ∈ S', Group.IsNonabelianSimple U :=
      fun U hU ↦ hSimp U (Finset.mem_insert_of_mem hU)
    have hComm' : ∀ T₁ ∈ S', ∀ T₂ ∈ S', T₁ ≠ T₂ →
        ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x :=
      fun T₁ h₁ T₂ h₂ hne ↦
        hComm T₁ (Finset.mem_insert_of_mem h₁) T₂ (Finset.mem_insert_of_mem h₂) hne
    have ih' := ih hSimp' hComm'
    let A : Subgroup G := S'.sup id
    have hA_comm_T : A ≤ Subgroup.centralizer (T : Set G) :=
      Finset.sup_le fun U hU u hu ↦ Subgroup.mem_centralizer_iff.mpr fun t ht ↦
        (hComm U (Finset.mem_insert_of_mem hU) T (Finset.mem_insert_self T S')
          (fun hEq ↦ hT (hEq ▸ hU)) u hu t ht).symm
    have hA_norm_T : A ≤ Subgroup.normalizer (T : Set G) :=
      hA_comm_T.trans (Subgroup.centralizer_le_normalizer _)
    have hT_simp : Group.IsNonabelianSimple T := hSimp T (Finset.mem_insert_self T S')
    have hsup : (insert T S').sup id = T ⊔ A := by rw [Finset.sup_insert]; rfl
    intro z hz hzc
    rw [hsup] at hz hzc
    obtain ⟨t, ht, a, ha, rfl⟩ := exists_mul_of_mem_sup_of_normal hA_norm_T hz
    have ht_center : (⟨t, ht⟩ : T) ∈ Subgroup.center T := by
      rw [Subgroup.mem_center_iff]
      intro t'
      have hw := hzc t'.1 (Subgroup.mem_sup_left t'.2)
      have hta : a * t'.1 = t'.1 * a :=
        (Subgroup.mem_centralizer_iff.mp (hA_comm_T ha) t'.1 t'.2).symm
      have hmul : t'.1 * t * a = t * t'.1 * a := by
        calc t'.1 * t * a = t'.1 * (t * a) := mul_assoc _ _ _
          _ = (t * a) * t'.1 := hw
          _ = t * (a * t'.1) := mul_assoc _ _ _
          _ = t * (t'.1 * a) := by rw [hta]
          _ = t * t'.1 * a := (mul_assoc _ _ _).symm
      exact Subtype.ext (mul_right_cancel hmul)
    have ht1 : t = 1 :=
      congrArg (fun u : T ↦ u.1)
        ((Subgroup.mem_bot (G := T)).mp (hT_simp.center_eq_bot ▸ ht_center))
    subst ht1
    rw [one_mul] at hzc ⊢
    exact ih' a ha fun w hw ↦ hzc w (Subgroup.mem_sup_right hw)

private lemma normal_split_of_finset {S : Finset (Subgroup G)}
    (hSimp : ∀ T ∈ S, Group.IsNonabelianSimple T)
    (hComm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ →
      ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x)
    {N : Subgroup G} (hNE : N ≤ S.sup id)
    (hNnorm : S.sup id ≤ Subgroup.normalizer (N : Set G)) :
    ∃ S₁ S₂ : Finset (Subgroup G),
      S₁ ⊆ S ∧ S₂ ⊆ S ∧
      N = S₁.sup id ∧
      S.sup id ⊓ Subgroup.centralizer (N : Set G) = S₂.sup id ∧
      S.sup id = N ⊔ (S.sup id ⊓ Subgroup.centralizer (N : Set G)) ∧
      N ⊓ (S.sup id ⊓ Subgroup.centralizer (N : Set G)) = ⊥ := by
  classical
  let E := S.sup id
  let S₁ := S.filter (fun T ↦ T ≤ N)
  let S₂ := S.filter (fun T ↦ ¬ T ≤ N)
  have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
  have hS₂_sub : S₂ ⊆ S := Finset.filter_subset _ _
  have hS_union : S₁ ∪ S₂ = S := by
    ext T; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hS₁_le : S₁.sup id ≤ N := Finset.sup_le fun T hT ↦ (Finset.mem_filter.mp hT).2
  have hS₂_le_E : S₂.sup id ≤ E := Finset.sup_mono hS₂_sub
  have hS₂_le_C : S₂.sup id ≤ Subgroup.centralizer (N : Set G) := by
    refine Finset.sup_le fun T hT ↦ ?_
    obtain ⟨hTS, hnot⟩ := Finset.mem_filter.mp hT
    have hT_le_E : T ≤ E := Finset.le_sup (f := id) hTS
    have hT_norm : E ≤ Subgroup.normalizer (T : Set G) := sup_finset_le_normalizer hComm hTS
    have hTN_norm : ((T ⊓ N).subgroupOf T).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr
        (le_trans (le_inf Subgroup.le_normalizer (hT_le_E.trans hNnorm))
          Subgroup.inf_normalizer_le_normalizer_inf)
    have hT_simp : IsSimpleGroup T := (hSimp T hTS).toIsSimpleGroup
    have hinf : T ⊓ N = ⊥ := by
      rcases hT_simp.eq_bot_or_eq_top_of_normal ((T ⊓ N).subgroupOf T) with hbot | htop
      · rw [eq_bot_iff]; intro x hx
        have hx' : (⟨x, hx.1⟩ : T) ∈ (T ⊓ N).subgroupOf T := hx
        rw [hbot] at hx'
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val ((Subgroup.mem_bot (G := T)).mp hx'))
      · exfalso; refine hnot fun t ht ↦ ?_
        have ht' : (⟨t, ht⟩ : T) ∈ (T ⊓ N).subgroupOf T := htop ▸ Subgroup.mem_top _
        exact ht'.2
    intro t ht
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    exact (comm_of_inf_eq_bot_of_normal hT_le_E hNE hT_norm hNnorm hinf ht hn).symm
  have hE_eq : E = S₁.sup id ⊔ S₂.sup id := by
    change S.sup id = _
    rw [← hS_union, Finset.sup_union]
  have hS₂_norm_S₁ : S₂.sup id ≤ Subgroup.normalizer ((S₁.sup id : Subgroup G) : Set G) :=
    (hS₂_le_C.trans (Subgroup.centralizer_le hS₁_le)).trans
      (Subgroup.centralizer_le_normalizer _)
  have hN_eq : N = S₁.sup id := by
    refine le_antisymm (fun x hx ↦ ?_) hS₁_le
    have hxE : x ∈ S₁.sup id ⊔ S₂.sup id := hE_eq ▸ (hNE hx : x ∈ E)
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_normal hS₂_norm_S₁ hxE
    have hbN : b ∈ N := by
      have := N.mul_mem (N.inv_mem (hS₁_le ha)) hx
      rwa [inv_mul_cancel_left] at this
    have hb_comm : ∀ w ∈ E, w * b = b * w := by
      have hle : E ≤ Subgroup.centralizer ({b} : Set G) := by
        rw [hE_eq]
        refine sup_le ?_ ?_
        · intro w hw
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact Subgroup.mem_centralizer_iff.mp (hS₂_le_C hb) w (hS₁_le hw)
        · intro w hw
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact (Subgroup.mem_centralizer_iff.mp (hS₂_le_C hw) b hbN).symm
      intro w hw
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle hw)
    have hb1 : b = 1 := sup_finset_center_eq_bot S hSimp hComm b (hS₂_le_E hb) hb_comm
    simpa only [hb1, mul_one] using ha
  have hC_eq : E ⊓ Subgroup.centralizer (N : Set G) = S₂.sup id := by
    refine le_antisymm (fun x ⟨hxE, hxC⟩ ↦ ?_) (le_inf hS₂_le_E hS₂_le_C)
    have hxE' : x ∈ S₁.sup id ⊔ S₂.sup id := hE_eq ▸ hxE
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_normal hS₂_norm_S₁ hxE'
    have haC : a ∈ Subgroup.centralizer (N : Set G) := by
      have := (Subgroup.centralizer (N : Set G)).mul_mem hxC
        ((Subgroup.centralizer (N : Set G)).inv_mem (hS₂_le_C hb))
      rwa [mul_inv_cancel_right] at this
    have ha_comm : ∀ w ∈ E, w * a = a * w := by
      have hle : E ≤ Subgroup.centralizer ({a} : Set G) := by
        rw [hE_eq]
        refine sup_le ?_ ?_
        · intro w hw
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact Subgroup.mem_centralizer_iff.mp haC w (hS₁_le hw)
        · intro w hw
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact (Subgroup.mem_centralizer_iff.mp (hS₂_le_C hw) a (hS₁_le ha)).symm
      intro w hw
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle hw)
    have haE : a ∈ S.sup id := (Finset.sup_mono (f := id) hS₁_sub) ha
    have ha1 : a = 1 := sup_finset_center_eq_bot S hSimp hComm a haE ha_comm
    simpa only [ha1, one_mul] using hb
  have hinf_bot : N ⊓ (E ⊓ Subgroup.centralizer (N : Set G)) = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxN, hxE, hxC⟩
    rw [Subgroup.mem_bot]
    refine sup_finset_center_eq_bot S hSimp hComm x hxE ?_
    have hle : E ≤ Subgroup.centralizer ({x} : Set G) := by
      rw [hE_eq]
      refine sup_le ?_ ?_
      · intro w hw
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact Subgroup.mem_centralizer_iff.mp hxC w (hS₁_le hw)
      · intro w hw
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact (Subgroup.mem_centralizer_iff.mp (hS₂_le_C hw) x hxN).symm
    intro w hw
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle hw)
  refine ⟨S₁, S₂, hS₁_sub, hS₂_sub, hN_eq, hC_eq, ?_, hinf_bot⟩
  change E = _
  rw [hC_eq, hN_eq]
  exact hE_eq

private lemma mem_of_isSimple_normal_le {S : Finset (Subgroup G)}
    (hSimp : ∀ T ∈ S, Group.IsNonabelianSimple T)
    (hComm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ ≠ T₂ →
      ∀ x ∈ T₁, ∀ y ∈ T₂, x * y = y * x)
    {U : Subgroup G} (hUE : U ≤ S.sup id) (hUnorm : S.sup id ≤ Subgroup.normalizer (U : Set G))
    (hUsimp : IsSimpleGroup U) :
    U ∈ S := by
  obtain ⟨S₁, _, hS₁_sub, _, hUeq, _, _, _⟩ := normal_split_of_finset hSimp hComm hUE hUnorm
  have hU_ne : U ≠ ⊥ := fun hbot ↦ by
    have : Nontrivial U := hUsimp.toNontrivial
    obtain ⟨u, hu⟩ := exists_ne (1 : U)
    exact hu (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ u.2)))
  have hS₁_ne : S₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sup_empty] at hUeq
    exact hU_ne hUeq
  obtain ⟨T, hTS₁⟩ := hS₁_ne
  have hTS : T ∈ S := hS₁_sub hTS₁
  have hTU : T ≤ U := hUeq ▸ Finset.le_sup (f := id) hTS₁
  have hTnorm : (T.subgroupOf U).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hTU).mpr
      (hUE.trans (sup_finset_le_normalizer hComm hTS))
  have hT_ne : T.subgroupOf U ≠ ⊥ := fun hbot ↦ by
    have : Nontrivial T := (hSimp T hTS).toIsSimpleGroup.toNontrivial
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have hm : (⟨t.1, hTU t.2⟩ : U) ∈ T.subgroupOf U := t.2
    rw [hbot] at hm
    exact ht (Subtype.ext (congrArg (fun u : U ↦ u.1) ((Subgroup.mem_bot (G := U)).mp hm)))
  have hTtop : T.subgroupOf U = ⊤ :=
    (hUsimp.eq_bot_or_eq_top_of_normal (T.subgroupOf U)).resolve_left hT_ne
  have hUT : U ≤ T := fun u hu ↦ by
    have hm : (⟨u, hu⟩ : U) ∈ T.subgroupOf U := hTtop ▸ Subgroup.mem_top _
    exact hm
  exact (le_antisymm hUT hTU) ▸ hTS

private lemma isSemisimple_sup_of_normal {A B H : Subgroup G}
    (hAH : A ≤ H) (hBH : B ≤ H)
    (hAn : H ≤ Subgroup.normalizer (A : Set G))
    (hBn : H ≤ Subgroup.normalizer (B : Set G))
    (hA : IsSemisimple A) (hB : IsSemisimple B) :
    IsSemisimple (A ⊔ B) := by
  classical
  obtain ⟨S_A, hSimpA, hCommA, rfl⟩ := hA
  obtain ⟨S_B, hSimpB, hCommB, rfl⟩ := hB
  let N := S_A.sup id ⊓ S_B.sup id
  have hN_le : N ≤ S_A.sup id := inf_le_left
  have hN_norm : S_A.sup id ≤ Subgroup.normalizer (N : Set G) :=
    (le_inf Subgroup.le_normalizer (hAH.trans hBn)).trans Subgroup.inf_normalizer_le_normalizer_inf
  obtain ⟨_, S_A', _, hSA'_sub, _, hA'eq, hAsplit, hNA'_bot⟩ :=
    normal_split_of_finset hSimpA hCommA hN_le hN_norm
  let A' := S_A.sup id ⊓ Subgroup.centralizer (N : Set G)
  have hH_norm_N : H ≤ Subgroup.normalizer (N : Set G) :=
    (le_inf hAn hBn).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hH_norm_A' : H ≤ Subgroup.normalizer (A' : Set G) :=
    (le_inf hAn (le_normalizer_centralizer hH_norm_N)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hA'_inf_B : A' ⊓ S_B.sup id = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxA', hxB⟩
    have hxN : x ∈ N := ⟨hxA'.1, hxB⟩
    exact hNA'_bot ▸ (⟨hxN, hxA'⟩ : x ∈ N ⊓ A')
  have hA'_comm_B : ∀ a ∈ A', ∀ b ∈ S_B.sup id, a * b = b * a := fun a ha b hb ↦
    comm_of_inf_eq_bot_of_normal (inf_le_left.trans hAH) hBH hH_norm_A' hBn hA'_inf_B ha hb
  refine ⟨S_A' ∪ S_B, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne x hx y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hT with h | h
    · exact hSimpA T (hSA'_sub h)
    · exact hSimpB T h
  · rcases Finset.mem_union.mp h₁ with h₁' | h₁' <;>
      rcases Finset.mem_union.mp h₂ with h₂' | h₂'
    · exact hCommA T₁ (hSA'_sub h₁') T₂ (hSA'_sub h₂') hne x hx y hy
    · have hxA' : x ∈ S_A.sup id ⊓ Subgroup.centralizer (N : Set G) :=
        hA'eq.symm ▸ Finset.le_sup (f := id) h₁' hx
      exact hA'_comm_B x hxA' y (Finset.le_sup (f := id) h₂' hy)
    · have hyA' : y ∈ S_A.sup id ⊓ Subgroup.centralizer (N : Set G) :=
        hA'eq.symm ▸ Finset.le_sup (f := id) h₂' hy
      exact (hA'_comm_B y hyA' x (Finset.le_sup (f := id) h₁' hx)).symm
    · exact hCommB T₁ h₁' T₂ h₂' hne x hx y hy
  · rw [Finset.sup_union, ← hA'eq]
    refine le_antisymm (sup_le ?_ le_sup_right)
      (sup_le (le_trans inf_le_left le_sup_left) le_sup_right)
    calc S_A.sup id = N ⊔ A' := hAsplit
      _ ≤ S_B.sup id ⊔ A' := sup_le_sup_right inf_le_right A'
      _ = A' ⊔ S_B.sup id := sup_comm _ _

private lemma isSemisimple_map_conj {A : Subgroup G} (hA : IsSemisimple A) (g : G) :
    IsSemisimple (A.map (MulAut.conj g).toMonoidHom) := by
  classical
  obtain ⟨S, hSimp, hComm, rfl⟩ := hA
  let φ := (MulAut.conj g).toMonoidHom
  refine ⟨S.image (fun T ↦ T.map φ), ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨T, hTS, rfl⟩ := Finset.mem_image.mp hU
    have : Group.IsNonabelianSimple T := hSimp T hTS
    exact Group.IsNonabelianSimple.of_mulEquiv
      (T.equivMapOfInjective φ (MulAut.conj g).injective)
  · intro U₁ h₁ U₂ h₂ hne x hx y hy
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp h₂
    have hTne : T₁ ≠ T₂ := fun hEq ↦ hne (congrArg (fun T : Subgroup G ↦ T.map φ) hEq)
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← map_mul, ← map_mul, hComm T₁ hT₁ T₂ hT₂ hTne a ha b hb]
  · rw [Finset.sup_image]
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap]
      exact Finset.sup_le fun T hT ↦
        Subgroup.map_le_iff_le_comap.mp (Finset.le_sup (f := fun U : Subgroup G ↦ U.map φ) hT)
    · exact Finset.sup_le fun T hT ↦ Subgroup.map_mono (Finset.le_sup (f := id) hT)

private lemma isSemisimple_finset_sup_of_normal {ι : Type*} (s : Finset ι)
    (f : ι → Subgroup G) {H : Subgroup G}
    (hle : ∀ i ∈ s, f i ≤ H) (hnorm : ∀ i ∈ s, H ≤ Subgroup.normalizer (f i : Set G))
    (hss : ∀ i ∈ s, IsSemisimple (f i)) :
    IsSemisimple (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using isSemisimple_bot
  | @insert a s' ha ih =>
    rw [Finset.sup_insert]
    have hle' : ∀ i ∈ s', f i ≤ H := fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    have hnorm' : ∀ i ∈ s', H ≤ Subgroup.normalizer (f i : Set G) :=
      fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi)
    have hss' : ∀ i ∈ s', IsSemisimple (f i) := fun i hi ↦ hss i (Finset.mem_insert_of_mem hi)
    have hsup_norm : H ≤ Subgroup.normalizer ((s'.sup f : Subgroup G) : Set G) := by
      rw [Subgroup.le_normalizer_iff]
      intro h hh x hx
      have hmap : (s'.sup f).map (MulAut.conj h).toMonoidHom ≤ s'.sup f := by
        rw [Subgroup.map_le_iff_le_comap]
        refine Finset.sup_le fun i hi ↦ Subgroup.map_le_iff_le_comap.mp ?_
        have hfi : (f i).map (MulAut.conj h).toMonoidHom = f i :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm' i hi hh)
        rw [hfi]
        exact Finset.le_sup (f := f) hi
      exact hmap ⟨x, hx, rfl⟩
    exact isSemisimple_sup_of_normal
      (hle a (Finset.mem_insert_self a s'))
      (Finset.sup_le hle')
      (hnorm a (Finset.mem_insert_self a s'))
      hsup_norm
      (hss a (Finset.mem_insert_self a s'))
      (ih hle' hnorm' hss')

private lemma isSemisimple_of_isMinimalNormal [Finite G] {K : Subgroup G}
    {M : Subgroup K} (hM : PaperLib.Subgroup.IsMinimalNormal M) (hNotComm : ¬ IsMulCommutative M) :
    IsSemisimple (M.map K.subtype) := by
  classical
  obtain ⟨s, T, _, hT, ⟨e⟩⟩ :=
    Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal hM hNotComm
  let emb (i : Fin s) : T →* G :=
    { toFun := fun t ↦ ((e.symm (fun j ↦ if j = i then t else 1) : M) : K).1
      map_one' := by
        have h1 : (fun j : Fin s ↦ if j = i then (1 : T) else 1) = 1 :=
          funext fun _ ↦ ite_self _
        simp only [h1, map_one, OneMemClass.coe_one]
      map_mul' := fun a b ↦ by
        have hm : (fun j : Fin s ↦ if j = i then a * b else 1) =
            (fun j ↦ if j = i then a else 1) * (fun j ↦ if j = i then b else 1) :=
          funext fun _ ↦ by simp only [Pi.mul_apply]; split_ifs <;> simp
        simp only [hm, map_mul, Subgroup.coe_mul] }
  have hemb_inj : ∀ i : Fin s, Function.Injective (emb i) := fun i a b hEq ↦ by
    have hM_eq : e.symm (fun j ↦ if j = i then a else 1) =
        e.symm (fun j ↦ if j = i then b else 1) := Subtype.ext (Subtype.ext hEq)
    simpa only [↓reduceIte] using congrFun (e.symm.injective hM_eq) i
  have hemb_comm :
      ∀ i j : Fin s, i ≠ j → ∀ a b : T, emb i a * emb j b = emb j b * emb i a := by
    intro i j hij a b
    have hpi :
        (fun k : Fin s ↦ if k = i then a else 1) *
          (fun k : Fin s ↦ if k = j then b else 1) =
        (fun k : Fin s ↦ if k = j then b else 1) *
          (fun k : Fin s ↦ if k = i then a else 1) := by
      funext k; simp only [Pi.mul_apply]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hMeq := congrArg e.symm hpi
    simp only [map_mul] at hMeq
    exact congrArg (fun x : M ↦ (x.1 : G)) hMeq
  let F : Fin s → Subgroup G := fun i ↦ (emb i).range
  refine ⟨Finset.univ.image F, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    have : Group.IsNonabelianSimple T := hT
    exact Group.IsNonabelianSimple.of_mulEquiv
      (MulEquiv.ofBijective (emb i).rangeRestrict
        ⟨fun a b h ↦ hemb_inj i (congrArg (fun x : (emb i).range ↦ x.1) h),
          (emb i).rangeRestrict_surjective⟩)
  · intro U₁ h₁ U₂ h₂ hne x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    have hij : i ≠ j := fun hEq ↦ hne (hEq ▸ rfl)
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact hemb_comm i j hij a b
  · rw [Finset.sup_image]
    refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ by
      rintro _ ⟨t, rfl⟩; exact ⟨_, (e.symm _).2, rfl⟩)
    rintro _ ⟨k, hkM, rfl⟩
    let m : M := ⟨k, hkM⟩
    let f : Fin s → T := e m
    have hprefix : ∀ r : ℕ, r ≤ s →
        ((e.symm (fun j : Fin s ↦ if j.1 < r then f j else 1) : M) : K).1 ∈
          Finset.univ.sup F := by
      intro r hr
      induction r with
      | zero =>
        have h1 : (fun j : Fin s ↦ if j.1 < 0 then f j else 1) = 1 :=
          funext fun j ↦ by simp only [Nat.not_lt_zero, ↓reduceIte, Pi.one_apply]
        rw [h1, map_one]; exact (Finset.univ.sup F).one_mem
      | succ r ih =>
        let i : Fin s := ⟨r, hr⟩
        have hsplit : (fun j : Fin s ↦ if j.1 < r + 1 then f j else 1) =
            (fun j : Fin s ↦ if j.1 < r then f j else 1) *
              (fun j : Fin s ↦ if j = i then f i else 1) := by
          funext j; simp only [Pi.mul_apply]
          by_cases hlt : j.1 < r
          · have hlt1 : j.1 < r + 1 := Nat.lt_succ_of_lt hlt
            have hne : j ≠ i := fun hEq ↦ by rw [hEq] at hlt; exact lt_irrefl r hlt
            simp only [hlt, hlt1, hne, ↓reduceIte, mul_one]
          · by_cases hji : j = i
            · subst hji; simp only [i, lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, one_mul]
            · have hnot : ¬ j.1 < r + 1 := fun h ↦ hji (Fin.ext (by dsimp [i]; omega))
              simp only [hlt, hnot, hji, ↓reduceIte, mul_one]
        rw [hsplit, map_mul, Subgroup.coe_mul, Subgroup.coe_mul]
        exact (Finset.univ.sup F).mul_mem (ih (Nat.le_of_succ_le hr))
          (Finset.le_sup (f := F) (Finset.mem_univ i) ⟨f i, rfl⟩)
    have hall : (fun j : Fin s ↦ if j.1 < s then f j else 1) = f :=
      funext fun j ↦ by simp only [j.isLt, ↓reduceIte]
    have hmem := hprefix s le_rfl
    rw [hall, e.symm_apply_apply] at hmem
    exact hmem

private lemma isSemisimple_socle_of_twPCoreIn_eq_bot [Finite G] {K : Subgroup G}
    (hpCore : ∀ p : ℕ, p.Prime → twPCoreIn p K = ⊥) :
    IsSemisimple ((Subgroup.socle K).map K.subtype) := by
  classical
  have hnot_comm : ∀ M : Subgroup K, PaperLib.Subgroup.IsMinimalNormal M →
    ¬ IsMulCommutative M := by
    intro M hM hComm
    obtain ⟨p, d, hp, _, ⟨e⟩⟩ :=
      Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative hM
    have : Fact p.Prime := ⟨hp⟩
    have hPM : IsPGroup p M := by
      intro x
      refine ⟨1, ?_⟩
      apply e.injective
      rw [pow_one, map_pow, map_one]
      funext i
      simp only [Pi.pow_apply, Pi.one_apply]
      rw [← ofAdd_toAdd (e x i), ← ofAdd_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, ofAdd_zero]
    have hPM_G : IsPGroup p (M.map K.subtype) := hPM.map K.subtype
    have hle_K : M.map K.subtype ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hnorm_K : K ≤ Subgroup.normalizer ((M.map K.subtype : Subgroup G) : Set G) := by
      rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hle_K]
      have heq : (M.map K.subtype).subgroupOf K = M := by
        ext x; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
          Subtype.coe_inj, exists_eq_right]
      rw [heq]; exact hM.normal
    have hle_bot : M.map K.subtype ≤ ⊥ :=
      (le_twPCoreIn hle_K hnorm_K hPM_G).trans (hpCore p hp).le
    have hM_bot : M = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hle_bot ⟨x, hx, rfl⟩)))
    exact hM.ne_bot hM_bot
  let S_min : Finset (Subgroup K) :=
    (Set.toFinite {M : Subgroup K | PaperLib.Subgroup.IsMinimalNormal M}).toFinset
  have hsoc_eq : (Subgroup.socle K).map K.subtype = S_min.sup (fun M ↦ M.map K.subtype) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.socle_le_iff]
      intro M hM
      rw [← Subgroup.map_le_iff_le_comap]
      exact Finset.le_sup (f := fun N : Subgroup K ↦ N.map K.subtype)
        ((Set.Finite.mem_toFinset _).mpr hM)
    · exact Finset.sup_le fun M hM ↦
        Subgroup.map_mono (Subgroup.le_socle_of_isMinimalNormal ((Set.Finite.mem_toFinset _).mp hM))
  rw [hsoc_eq]
  refine isSemisimple_finset_sup_of_normal S_min (fun M ↦ M.map K.subtype) (H := K)
    (fun M _ ↦ by rintro _ ⟨x, _, rfl⟩; exact x.2)
    (fun M hM ↦ ?_)
    (fun M hM ↦ ?_)
  · have hM' : PaperLib.Subgroup.IsMinimalNormal M := (Set.Finite.mem_toFinset _).mp hM
    have hleM : M.map K.subtype ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hleM]
    have heq : (M.map K.subtype).subgroupOf K = M := by
      ext x; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        Subtype.coe_inj, exists_eq_right]
    rw [heq]; exact hM'.normal
  · have hM' : PaperLib.Subgroup.IsMinimalNormal M := (Set.Finite.mem_toFinset _).mp hM
    exact isSemisimple_of_isMinimalNormal hM' (hnot_comm M hM')

private lemma isSemisimple_le_socle_of_normal [Finite G] {K A : Subgroup G}
    (hAK : A ≤ K) (hAnorm : K ≤ Subgroup.normalizer (A : Set G)) (hA : IsSemisimple A) :
    A ≤ (Subgroup.socle K).map K.subtype := by
  classical
  obtain ⟨S, hSimp, hComm, rfl⟩ := hA
  refine Finset.sup_le fun T hTS ↦ ?_
  have hT_le_A : T ≤ S.sup id := Finset.le_sup (f := id) hTS
  have hconj_mem : ∀ k : K, T.map (MulAut.conj k.1).toMonoidHom ∈ S := fun k ↦ by
    have hkA : (S.sup id).map (MulAut.conj k.1).toMonoidHom = S.sup id :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hAnorm k.2)
    have hU_le : T.map (MulAut.conj k.1).toMonoidHom ≤ S.sup id :=
      hkA ▸ Subgroup.map_mono hT_le_A
    have hU_norm : S.sup id ≤ Subgroup.normalizer
        ((T.map (MulAut.conj k.1).toMonoidHom : Subgroup G) : Set G) :=
      hkA ▸ (Subgroup.map_mono (sup_finset_le_normalizer hComm hTS)).trans
        (Subgroup.le_normalizer_map _)
    have hU_simp : IsSimpleGroup (T.map (MulAut.conj k.1).toMonoidHom) :=
      have : IsSimpleGroup T := (hSimp T hTS).toIsSimpleGroup
      (T.equivMapOfInjective (MulAut.conj k.1).toMonoidHom
        (MulAut.conj k.1).injective).symm.isSimpleGroup
    exact mem_of_isSimple_normal_le hSimp hComm hU_le hU_norm hU_simp
  let _ : Fintype K := Fintype.ofFinite K
  let S_M : Finset (Subgroup G) :=
    Finset.univ.image (fun k : K ↦ T.map (MulAut.conj k.1).toMonoidHom)
  have hSM_sub : S_M ⊆ S := fun U hU ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU; exact hconj_mem k
  let M : Subgroup G := S_M.sup id
  have hTM : T ≤ M := by
    have hTmem : T ∈ S_M := Finset.mem_image.mpr
      ⟨1, Finset.mem_univ 1, map_conj_one_eq T⟩
    exact Finset.le_sup (f := id) hTmem
  have hMK : M ≤ K := (Finset.sup_mono hSM_sub).trans hAK
  have hMnorm : K ≤ Subgroup.normalizer (M : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro k hk x hx
    have hmap : M.map (MulAut.conj k).toMonoidHom ≤ M := by
      rw [Subgroup.map_le_iff_le_comap]
      refine Finset.sup_le fun U hU ↦ Subgroup.map_le_iff_le_comap.mp ?_
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hU
      dsimp only [id_eq]
      rw [Subgroup.map_map]
      have hc : (MulAut.conj k).toMonoidHom.comp (MulAut.conj k₀.1).toMonoidHom =
          (MulAut.conj (⟨k, hk⟩ * k₀ : K).1).toMonoidHom := by
        ext z; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Subgroup.coe_mul]; group
      rw [hc]
      exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨⟨k, hk⟩ * k₀, Finset.mem_univ _, rfl⟩)
    exact hmap ⟨x, hx, rfl⟩
  have hM_min : PaperLib.Subgroup.IsMinimalNormal (M.subgroupOf K) := by
    have hN : (M.subgroupOf K).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hMK).mpr hMnorm
    have hne : M.subgroupOf K ≠ ⊥ := fun hbot ↦ by
      have : Nontrivial T := (hSimp T hTS).toIsSimpleGroup.toNontrivial
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      have hm : (⟨t.1, hMK (hTM t.2)⟩ : K) ∈ M.subgroupOf K := hTM t.2
      rw [hbot] at hm
      exact ht (Subtype.ext (congrArg (fun k : K ↦ k.1) ((Subgroup.mem_bot (G := K)).mp hm)))
    refine ⟨hN, hne, fun R hRN hRM ↦ ?_⟩
    by_cases hRbot : R = ⊥
    · exact Or.inl hRbot
    · right
      let R_G : Subgroup G := R.map K.subtype
      have hRG_le_M : R_G ≤ M := by
        rintro _ ⟨x, hxR, rfl⟩; exact hRM hxR
      have hRG_norm_K : K ≤ Subgroup.normalizer (R_G : Set G) := by
        rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (hRG_le_M.trans hMK)]
        have heq : R_G.subgroupOf K = R := by
          ext x; simp only [R_G, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
            Subtype.coe_inj, exists_eq_right]
        rw [heq]; exact hRN
      have hRG_norm_M : M ≤ Subgroup.normalizer (R_G : Set G) := hMK.trans hRG_norm_K
      have hSimpM : ∀ U ∈ S_M, Group.IsNonabelianSimple U := fun U hU ↦ hSimp U (hSM_sub hU)
      have hCommM : ∀ U₁ ∈ S_M, ∀ U₂ ∈ S_M, U₁ ≠ U₂ →
          ∀ x ∈ U₁, ∀ y ∈ U₂, x * y = y * x :=
        fun U₁ h₁ U₂ h₂ hne ↦ hComm U₁ (hSM_sub h₁) U₂ (hSM_sub h₂) hne
      obtain ⟨S₁, _, hS₁_sub, _, hRGe, _, _, _⟩ :=
        normal_split_of_finset hSimpM hCommM hRG_le_M hRG_norm_M
      have hRG_ne : R_G ≠ ⊥ := fun hbot ↦ hRbot <| eq_bot_iff.mpr fun x hx ↦
        (Subgroup.mem_bot (G := K)).mpr
          (Subtype.ext ((Subgroup.mem_bot (G := G)).mp (hbot ▸ (⟨x, hx, rfl⟩ : x.1 ∈ R_G))))
      have hS₁_ne : S₁.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sup_empty] at hRGe
        exact hRG_ne hRGe
      obtain ⟨U, hUS₁⟩ := hS₁_ne
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp (hS₁_sub hUS₁)
      have hU_le_RG : T.map (MulAut.conj k₀.1).toMonoidHom ≤ R_G :=
        hRGe ▸ Finset.le_sup (f := id) hUS₁
      have hM_le_RG : M ≤ R_G := by
        refine Finset.sup_le fun V hV ↦ ?_
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hV
        rintro _ ⟨t, ht, rfl⟩
        have hm1 : k₀.1 * t * k₀.1⁻¹ ∈ R_G := hU_le_RG ⟨t, ht, rfl⟩
        have hm2 := (Subgroup.le_normalizer_iff.mp hRG_norm_K) (k.1 * k₀.1⁻¹)
          (K.mul_mem k.2 (K.inv_mem k₀.2)) (k₀.1 * t * k₀.1⁻¹) hm1
        have heq : (k.1 * k₀.1⁻¹) * (k₀.1 * t * k₀.1⁻¹) * (k.1 * k₀.1⁻¹)⁻¹ =
            k.1 * t * k.1⁻¹ := by group
        rwa [heq] at hm2
      refine le_antisymm hRM fun x hxM ↦ ?_
      obtain ⟨y, hyR, hyx⟩ := hM_le_RG hxM
      exact (Subtype.ext hyx) ▸ hyR
  have hM_le_soc : M ≤ (Subgroup.socle K).map K.subtype := by
    intro m hm
    exact ⟨⟨m, hMK hm⟩, Subgroup.le_socle_of_isMinimalNormal hM_min hm, rfl⟩
  exact hTM.trans hM_le_soc

private lemma tw_char_eq_bot {G₁ G₂ N₁ N₂ C : Subgroup G} {g : G}
    (hN₁_le : N₁ ≤ G₁ ⊓ G₂)
    (hg_G : G₁.map (MulAut.conj g).toMonoidHom = G₂)
    (hg_K : (N₁ ⊓ N₂).map (MulAut.conj g).toMonoidHom = N₁ ⊓ N₂)
    (hno_common : ∀ H : Subgroup G, H ≤ G₁ ⊓ G₂ →
      G₁ ≤ Subgroup.normalizer (H : Set G) →
      G₂ ≤ Subgroup.normalizer (H : Set G) → H = ⊥)
    (hCK : C ≤ N₁ ⊓ N₂) (hChar : (C.subgroupOf (N₁ ⊓ N₂)).Characteristic)
    (hnorm : G₁ ≤ Subgroup.normalizer (C : Set G) ∨
      G₂ ≤ Subgroup.normalizer (C : Set G)) :
    C = ⊥ := by
  have hK_le_B : N₁ ⊓ N₂ ≤ G₁ ⊓ G₂ := inf_le_left.trans hN₁_le
  have hCg : C.map (MulAut.conj g).toMonoidHom = C :=
    map_conj_eq_of_characteristic hCK hChar hg_K
  have hCg_inv : C.map (MulAut.conj g⁻¹).toMonoidHom = C := map_conj_inv_eq hCg
  have hG₂_inv : G₂.map (MulAut.conj g⁻¹).toMonoidHom = G₁ := map_conj_inv_eq hg_G
  rcases hnorm with h1 | h2
  · have h2 : G₂ ≤ Subgroup.normalizer (C : Set G) :=
      hg_G ▸ hCg ▸ (Subgroup.map_mono h1).trans (Subgroup.le_normalizer_map _)
    exact hno_common C (hCK.trans hK_le_B) h1 h2
  · have h1 : G₁ ≤ Subgroup.normalizer (C : Set G) :=
      hG₂_inv ▸ hCg_inv ▸ (Subgroup.map_mono h2).trans (Subgroup.le_normalizer_map _)
    exact hno_common C (hCK.trans hK_le_B) h1 h2

private lemma tw_sylow_normalizer_le [Finite G] {G₁ G₂ N₁ N₂ : Subgroup G}
    (hN₁_le : N₁ ≤ G₁ ⊓ G₂) (hN₂_le : N₂ ≤ G₁ ⊓ G₂)
    (hN₁_norm : G₁ ≤ Subgroup.normalizer (N₁ : Set G))
    (hN₂_norm : G₂ ≤ Subgroup.normalizer (N₂ : Set G))
    (hB₂_coat : IsCoatom ((G₁ ⊓ G₂).subgroupOf G₂))
    (hchar_bot : ∀ C : Subgroup G, C ≤ N₁ ⊓ N₂ →
      (C.subgroupOf (N₁ ⊓ N₂)).Characteristic →
      (G₁ ≤ Subgroup.normalizer (C : Set G) ∨
        G₂ ≤ Subgroup.normalizer (C : Set G)) → C = ⊥)
    {q : ℕ} [Fact q.Prime] (hq : q ∣ Nat.card (N₁ ⊓ N₂ : Subgroup G))
    (Q : Sylow q (N₁ ⊓ N₂ : Subgroup G)) :
    G₂ ⊓ Subgroup.normalizer
      (((Q : Subgroup (N₁ ⊓ N₂ : Subgroup G)).map
        (N₁ ⊓ N₂).subtype : Subgroup G) : Set G) ≤ G₁ ⊓ G₂ := by
  let B := G₁ ⊓ G₂
  let K := N₁ ⊓ N₂
  have hK_le_B : K ≤ B := inf_le_left.trans hN₁_le
  have hB_norm_K := inf_le_normalizer_inf_of_le hN₁_norm hN₂_norm
  let Q_G : Subgroup G := (Q : Subgroup K).map K.subtype
  let L₀ : Subgroup K := ⨆ P : Sylow q K, (P : Subgroup K)
  have hL₀_char : L₀.Characteristic := by
    refine Subgroup.characteristic_iff_map_le.mpr fun e ↦ ?_
    rw [Subgroup.map_le_iff_le_comap]
    refine iSup_le fun P ↦ Subgroup.map_le_iff_le_comap.mp ?_
    exact le_iSup (fun P' : Sylow q K ↦ (P' : Subgroup K))
      (P.mapSurjective (f := e.toMonoidHom) e.surjective)
  let L : Subgroup G := L₀.map K.subtype
  have hLK : L ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hL_char : (L.subgroupOf K).Characteristic := by
    have heq : L.subgroupOf K = L₀ := by
      ext x; simp only [L, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        Subtype.coe_inj, exists_eq_right]
    rw [heq]; exact hL₀_char
  have hQ_le_L : Q_G ≤ L :=
    Subgroup.map_mono (le_iSup (fun P : Sylow q K ↦ (P : Subgroup K)) Q)
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by
    have hQne : (Q : Subgroup K) ≠ ⊥ := Sylow.ne_bot_of_dvd_card Q hq
    apply hQne
    rw [eq_bot_iff]; intro x hx
    exact (Subgroup.mem_bot (G := K)).mpr
      (Subtype.ext ((Subgroup.mem_bot (G := G)).mp (hbot ▸ hQ_le_L ⟨x, hx, rfl⟩)))
  by_contra hnot
  have hB_le : B ≤ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) := fun b hb ↦ by
    obtain ⟨k, hk, y, hy, rfl⟩ := exists_mul_mem_normalizer_of_sylow hK_le_B hB_norm_K Q hb
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk.2)
      (Subgroup.mem_sup_right ⟨hy.1.2, hy.2⟩)
  have hG₂_eq : N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) = G₂ := by
    have hsup_eq : B ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) = G₂ :=
      sup_eq_of_isCoatom inf_le_right inf_le_left hB₂_coat hnot
    refine le_antisymm (sup_le (hN₂_le.trans inf_le_right) inf_le_left) ?_
    calc G₂ = B ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) := hsup_eq.symm
      _ ≤ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) := sup_le hB_le le_sup_right
  let M₂ : Subgroup G := ⨆ x : G₂, Q_G.map (MulAut.conj x.1).toMonoidHom
  have hL_le_M₂ : L ≤ M₂ := by
    rintro _ ⟨x, hxL₀, rfl⟩
    have hsub : L₀ ≤ M₂.comap K.subtype := by
      refine iSup_le fun P ↦ ?_
      obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Q P
      intro p hp
      change p.1 ∈ M₂
      have hmem : (k⁻¹ * p * k) ∈ (Q : Subgroup K) := by
        rw [← hk] at hp
        exact (mem_sylow_smul_iff k p Q).mp hp
      have hconj : k.1 * (k⁻¹ * p * k).1 * k.1⁻¹ = p.1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      exact le_iSup (fun y : G₂ ↦ Q_G.map (MulAut.conj y.1).toMonoidHom)
        ⟨k.1, (hK_le_B k.2).2⟩ ⟨_, ⟨_, hmem, rfl⟩, hconj⟩
    exact hsub hxL₀
  have hM₂_le_L : M₂ ≤ L := by
    refine iSup_le fun x ↦ ?_
    have hx' : x.1 ∈ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) :=
      hG₂_eq.symm ▸ x.2
    obtain ⟨n, hn, y, ⟨_, hynorm⟩, hxy⟩ :=
      exists_mul_of_mem_sup_of_normal (inf_le_left.trans hN₂_norm) hx'
    have hyQ : Q_G.map (MulAut.conj y).toMonoidHom = Q_G :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hynorm
    have hmap_eq : Q_G.map (MulAut.conj x.1).toMonoidHom =
        Q_G.map (MulAut.conj n).toMonoidHom := by
      rw [hxy, show (MulAut.conj (n * y)).toMonoidHom =
          (MulAut.conj n).toMonoidHom.comp (MulAut.conj y).toMonoidHom from by
            ext z; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
              MulAut.conj_apply]; group,
        ← Subgroup.map_map, hyQ]
    rw [hmap_eq]
    have hnK : K.map (MulAut.conj n).toMonoidHom = K :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hB_norm_K (hN₂_le hn))
    let φ : MulAut K := conjSubgroupMulAut hnK
    rintro _ ⟨_, ⟨z, hzQ, rfl⟩, rfl⟩
    refine ⟨φ z, ?_, rfl⟩
    exact le_iSup (fun P : Sylow q K ↦ (P : Subgroup K))
      (Q.mapSurjective (f := φ.toMonoidHom) φ.surjective) ⟨z, hzQ, rfl⟩
  have hM₂_eq : M₂ = L := le_antisymm hM₂_le_L hL_le_M₂
  have hG₂_norm_L : G₂ ≤ Subgroup.normalizer (L : Set G) := by
    rw [← hM₂_eq, Subgroup.le_normalizer_iff]
    intro a ha z hz
    have hmap : M₂.map (MulAut.conj a).toMonoidHom ≤ M₂ := by
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun x ↦ Subgroup.map_le_iff_le_comap.mp ?_
      rw [Subgroup.map_map]
      have hc : (MulAut.conj a).toMonoidHom.comp (MulAut.conj x.1).toMonoidHom =
          (MulAut.conj (⟨a, ha⟩ * x : G₂).1).toMonoidHom := by
        ext w; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Subgroup.coe_mul]; group
      rw [hc]
      exact le_iSup (fun y : G₂ ↦ Q_G.map (MulAut.conj y.1).toMonoidHom) (⟨a, ha⟩ * x)
    exact hmap ⟨z, hz, rfl⟩
  exact hL_ne (hchar_bot L hLK hL_char (Or.inr hG₂_norm_L))

private lemma tw_isPGroup_of_twPCore_ne_bot [Finite G] {G₁ G₂ N₁ N₂ : Subgroup G}
    (hN₁_le : N₁ ≤ G₁ ⊓ G₂) (hN₂_le : N₂ ≤ G₁ ⊓ G₂)
    (hN₁_norm : G₁ ≤ Subgroup.normalizer (N₁ : Set G))
    (hN₂_norm : G₂ ≤ Subgroup.normalizer (N₂ : Set G))
    (hN₂_max : ∀ M : Subgroup G, M ≤ G₁ ⊓ G₂ →
      G₂ ≤ Subgroup.normalizer (M : Set G) → M ≤ N₂)
    (hB₂_coat : IsCoatom ((G₁ ⊓ G₂).subgroupOf G₂))
    (hchar_bot : ∀ C : Subgroup G, C ≤ N₁ ⊓ N₂ →
      (C.subgroupOf (N₁ ⊓ N₂)).Characteristic →
      (G₁ ≤ Subgroup.normalizer (C : Set G) ∨
        G₂ ≤ Subgroup.normalizer (C : Set G)) → C = ⊥)
    (hsylow_norm_le : ∀ {q : ℕ} [Fact q.Prime]
      (_ : q ∣ Nat.card (N₁ ⊓ N₂ : Subgroup G)) (Q : Sylow q (N₁ ⊓ N₂ : Subgroup G)),
      G₂ ⊓ Subgroup.normalizer
        (((Q : Subgroup (N₁ ⊓ N₂ : Subgroup G)).map
          (N₁ ⊓ N₂).subtype : Subgroup G) : Set G) ≤ G₁ ⊓ G₂)
    {p : ℕ} (hp : p.Prime) (hPK_ne : twPCoreIn p (N₁ ⊓ N₂) ≠ ⊥) :
    IsPGroup p (N₁ ⊓ N₂ : Subgroup G) := by
  classical
  let B := G₁ ⊓ G₂
  let K := N₁ ⊓ N₂
  have hK_le_B : K ≤ B := inf_le_left.trans hN₁_le
  have hB_norm_K := inf_le_normalizer_inf_of_le hN₁_norm hN₂_norm
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnotP
  have hnotPow : ¬ ∃ n : ℕ, Nat.card K = p ^ n := fun h ↦ hnotP (IsPGroup.iff_card.mpr h)
  have hcard_pos : 0 < Nat.card K := Nat.card_pos
  obtain ⟨q, hq_prime, hq_dvd, hqp⟩ :
      ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card K ∧ p ≠ q := by
    by_contra hall
    push Not at hall
    refine hnotPow ⟨(Nat.card K).factorization p, ?_⟩
    have hpf : (Nat.card K).primeFactors ⊆ {p} := fun r hr ↦ by
      rw [Finset.mem_singleton]
      rw [Nat.mem_primeFactors] at hr
      exact (hall r hr.1 hr.2.1).symm
    have hprod := Nat.prod_primeFactors_pow_factorization hcard_pos.ne'
    by_cases hpmem : p ∈ (Nat.card K).primeFactors
    · have heq : (Nat.card K).primeFactors = {p} :=
        Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.mpr hpmem)
      rw [heq, Finset.prod_singleton] at hprod
      exact hprod
    · have hempty : (Nat.card K).primeFactors = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦
          hpmem (Finset.mem_singleton.mp (hpf hr) ▸ hr)
      rw [hempty, Finset.prod_empty] at hprod
      have hfac0 : (Nat.card K).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hfac0, pow_zero]
      exact hprod
  have : Fact q.Prime := ⟨hq_prime⟩
  let P_K := twPCoreIn p K
  let P₁ := twPCoreIn p N₁
  have hPK_le_P₁ : P_K ≤ P₁ :=
    le_twPCoreIn ((twPCoreIn_le p K).trans inf_le_left)
      (le_normalizer_of_characteristic (twPCoreIn_le p K)
        (characteristic_subgroupOf_twPCoreIn p K)
        (hN₁_le.trans hB_norm_K))
      (isPGroup_twPCoreIn p K)
  have hG₁_norm_P₁ : G₁ ≤ Subgroup.normalizer (P₁ : Set G) :=
    le_normalizer_of_characteristic (twPCoreIn_le p N₁)
      (characteristic_subgroupOf_twPCoreIn p N₁) hN₁_norm
  have hP₁_not_le_N₂ : ¬ P₁ ≤ N₂ := fun hle ↦ by
    have hP₁_le_K : P₁ ≤ K := le_inf (twPCoreIn_le p N₁) hle
    have hP₁_le_PK : P₁ ≤ P_K :=
      le_twPCoreIn hP₁_le_K (hK_le_B.trans (inf_le_left.trans hG₁_norm_P₁))
        (isPGroup_twPCoreIn p N₁)
    have hEq : P_K = P₁ := le_antisymm hPK_le_P₁ hP₁_le_PK
    exact hPK_ne (hchar_bot P_K (twPCoreIn_le p K) (characteristic_subgroupOf_twPCoreIn p K)
      (Or.inl (hEq ▸ hG₁_norm_P₁)))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q K))
  let Q_G : Subgroup G := (Q : Subgroup K).map K.subtype
  let Q_in_N₂ : Subgroup N₂ := Q_G.subgroupOf N₂
  have hQ_le_K : Q_G ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hQ_le_N₂ : Q_G ≤ N₂ := hQ_le_K.trans inf_le_right
  have hQ_in_N₂_pGroup : IsPGroup q Q_in_N₂ := (Q.isPGroup.map K.subtype).comap_subtype
  obtain ⟨Q₂, hQ_le_Q₂⟩ := hQ_in_N₂_pGroup.exists_le_sylow
  let Q₂_G : Subgroup G := (Q₂ : Subgroup N₂).map N₂.subtype
  have hQG_le_Q₂G : Q_G ≤ Q₂_G :=
    fun x hx ↦ ⟨⟨x, hQ_le_N₂ hx⟩, hQ_le_Q₂ hx, rfl⟩
  have hQ₂G_le_N₂ : Q₂_G ≤ N₂ := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let P₀ : Subgroup G := P₁ ⊓ K
  let H : Subgroup G := P₁ ⊔ Q₂_G
  let M : Subgroup G := P₀ ⊔ Q₂_G
  have hB_norm_P₁ : B ≤ Subgroup.normalizer (P₁ : Set G) :=
    inf_le_left.trans hG₁_norm_P₁
  have hB_norm_P₀ : B ≤ Subgroup.normalizer (P₀ : Set G) :=
    (le_inf hB_norm_P₁ hB_norm_K).trans Subgroup.inf_normalizer_le_normalizer_inf
  have hQ₂_norm_P₀ : Q₂_G ≤ Subgroup.normalizer (P₀ : Set G) :=
    (hQ₂G_le_N₂.trans hN₂_le).trans hB_norm_P₀
  have hH_norm_M : H ≤ Subgroup.normalizer (M : Set G) := by
    refine sup_le ?_ (le_sup_right.trans Subgroup.le_normalizer)
    rw [Subgroup.le_normalizer_iff]
    intro a ha m hm
    obtain ⟨u, hu, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_normal hQ₂_norm_P₀ hm
    have hau : a * u * a⁻¹ ∈ P₀ :=
      (Subgroup.le_normalizer_iff.mp hB_norm_P₀) a (hN₁_le (twPCoreIn_le p N₁ ha)) u hu
    have hcomm1 : a * b * a⁻¹ * b⁻¹ ∈ P₁ := by
      have hba : b * a⁻¹ * b⁻¹ ∈ P₁ :=
        (Subgroup.le_normalizer_iff.mp hB_norm_P₁) b
          (hN₂_le (hQ₂G_le_N₂ hb)) a⁻¹ (P₁.inv_mem ha)
      have hmul := P₁.mul_mem ha hba
      rwa [show a * (b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ by group] at hmul
    have hcomm2 : a * b * a⁻¹ * b⁻¹ ∈ N₂ :=
      N₂.mul_mem ((Subgroup.le_normalizer_iff.mp hN₂_norm) a
        (hN₁_le (twPCoreIn_le p N₁ ha)).2 b (hQ₂G_le_N₂ hb))
        (N₂.inv_mem (hQ₂G_le_N₂ hb))
    have hcommP₀ : a * b * a⁻¹ * b⁻¹ ∈ P₀ :=
      ⟨hcomm1, ⟨twPCoreIn_le p N₁ hcomm1, hcomm2⟩⟩
    have hab : a * b * a⁻¹ ∈ M := by
      rw [show a * b * a⁻¹ = (a * b * a⁻¹ * b⁻¹) * b by group]
      exact M.mul_mem (Subgroup.mem_sup_left hcommP₀) (Subgroup.mem_sup_right hb)
    rw [show a * (u * b) * a⁻¹ = (a * u * a⁻¹) * (a * b * a⁻¹) by group]
    exact M.mul_mem (Subgroup.mem_sup_left hau) hab
  have hP₀_pGroup : IsPGroup p P₀ := (isPGroup_twPCoreIn p N₁).to_le inf_le_left
  have hQ₂G_qGroup : IsPGroup q Q₂_G := Q₂.isPGroup.map N₂.subtype
  have hQ₂_M_not_dvd : ¬ q ∣ (Q₂_G.subgroupOf M).index :=
    sylow_of_sup_coprime hqp hP₀_pGroup hQ₂G_qGroup hQ₂_norm_P₀
  let Q₂_M : Sylow q M := hQ₂G_qGroup.comap_subtype.toSylow hQ₂_M_not_dvd
  have hQ₂_M_map : (Q₂_M : Subgroup M).map M.subtype = Q₂_G :=
    map_subtype_subgroupOf_eq le_sup_right
  have hC_not_le_N₂ : ¬ (G₂ ⊓ Subgroup.centralizer (Q₂_G : Set G)) ≤ N₂ := by
    intro hle
    apply hP₁_not_le_N₂
    intro a ha
    obtain ⟨m, hmM, y, ⟨_, hy_norm⟩, rfl⟩ :=
      exists_mul_mem_normalizer_of_sylow (sup_le (inf_le_left.trans le_sup_left) le_sup_right)
        hH_norm_M Q₂_M (Subgroup.mem_sup_left ha)
    rw [hQ₂_M_map] at hy_norm
    obtain ⟨u, huP₀, b, hbQ₂, rfl⟩ := exists_mul_of_mem_sup_of_normal hQ₂_norm_P₀ hmM
    have hby_mem_P₁ : b * y ∈ P₁ := by
      have h1 : u⁻¹ * (u * b * y) ∈ P₁ := P₁.mul_mem (P₁.inv_mem huP₀.1) ha
      rwa [show u⁻¹ * (u * b * y) = b * y by group] at h1
    have hby_norm : b * y ∈ Subgroup.normalizer (Q₂_G : Set G) :=
      (Subgroup.normalizer (Q₂_G : Set G)).mul_mem (Subgroup.le_normalizer hbQ₂) hy_norm
    have hby_cent : b * y ∈ Subgroup.centralizer (Q₂_G : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      have hdisj : Disjoint P₁ Q₂_G :=
        IsPGroup.disjoint_of_ne p q hqp P₁ Q₂_G (isPGroup_twPCoreIn p N₁) hQ₂G_qGroup
      have hcomm1 : (b * y) * c * (b * y)⁻¹ * c⁻¹ ∈ P₁ := by
        have h1 : c * (b * y)⁻¹ * c⁻¹ ∈ P₁ :=
          (Subgroup.le_normalizer_iff.mp hB_norm_P₁) c (hN₂_le (hQ₂G_le_N₂ hc))
            (b * y)⁻¹ (P₁.inv_mem hby_mem_P₁)
        have h2 := P₁.mul_mem hby_mem_P₁ h1
        have hEq :
            (b * y) * (c * (b * y)⁻¹ * c⁻¹) = (b * y) * c * (b * y)⁻¹ * c⁻¹ := by group
        rwa [hEq] at h2
      have hcomm2 : (b * y) * c * (b * y)⁻¹ * c⁻¹ ∈ Q₂_G :=
        Q₂_G.mul_mem ((Subgroup.mem_normalizer_iff.mp hby_norm c).mp hc) (Q₂_G.inv_mem hc)
      have hbot : (b * y) * c * (b * y)⁻¹ * c⁻¹ = 1 :=
        Subgroup.mem_bot.mp (hdisj.eq_bot ▸ (⟨hcomm1, hcomm2⟩ : _ ∈ P₁ ⊓ Q₂_G))
      calc c * (b * y) = ((b * y) * c * (b * y)⁻¹ * c⁻¹)⁻¹ * ((b * y) * c) := by group
        _ = 1⁻¹ * ((b * y) * c) := by rw [hbot]
        _ = (b * y) * c := by rw [inv_one, one_mul]
    have hby_N₂ : b * y ∈ N₂ :=
      hle ⟨(hN₁_le (twPCoreIn_le p N₁ hby_mem_P₁)).2, hby_cent⟩
    rw [mul_assoc]
    exact N₂.mul_mem huP₀.2.2 hby_N₂
  let C := G₂ ⊓ Subgroup.centralizer (Q₂_G : Set G)
  let D := N₂ ⊔ C
  have hD_le_G₂ : D ≤ G₂ := sup_le (hN₂_le.trans inf_le_right) inf_le_left
  have hG₂_norm_D : G₂ ≤ Subgroup.normalizer (D : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro x hx d hd
    obtain ⟨n, hn, y, ⟨hyG₂, hy_norm⟩, rfl⟩ :=
      exists_mul_mem_normalizer_of_sylow (hN₂_le.trans inf_le_right) hN₂_norm Q₂ hx
    have hy_norm_D : y ∈ Subgroup.normalizer (D : Set G) := by
      have hy_norm_N₂ : y ∈ Subgroup.normalizer (N₂ : Set G) := hN₂_norm hyG₂
      have hy_norm_C : y ∈ Subgroup.normalizer (C : Set G) :=
        Subgroup.inf_normalizer_le_normalizer_inf
          ⟨Subgroup.le_normalizer hyG₂, le_normalizer_centralizer le_rfl hy_norm⟩
      exact Subgroup.inf_normalizer_le_normalizer_sup _ _ ⟨hy_norm_N₂, hy_norm_C⟩
    have hd1 : y * d * y⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hy_norm_D d).mp hd
    have hnD : n ∈ D := Subgroup.mem_sup_left hn
    rw [show (n * y) * d * (n * y)⁻¹ = n * (y * d * y⁻¹) * n⁻¹ by group]
    exact D.mul_mem (D.mul_mem hnD hd1) (D.inv_mem hnD)
  have hD_not_le_B : ¬ D ≤ B := fun hle ↦
    hC_not_le_N₂ (le_sup_right.trans (hN₂_max D hle hG₂_norm_D))
  have hG₂_eq : B ⊔ D = G₂ :=
    sup_eq_of_isCoatom inf_le_right hD_le_G₂ hB₂_coat hD_not_le_B
  have hB_le_N₂Q : B ≤ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) := fun b hb ↦ by
    obtain ⟨k, hk, y, hy, rfl⟩ := exists_mul_mem_normalizer_of_sylow hK_le_B hB_norm_K Q hb
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk.2)
      (Subgroup.mem_sup_right ⟨hy.1.2, hy.2⟩)
  have hC_le_N₂Q : C ≤ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) :=
    (le_inf inf_le_left (inf_le_right.trans
      ((Subgroup.centralizer_le hQG_le_Q₂G).trans
        (Subgroup.centralizer_le_normalizer _)))).trans le_sup_right
  have hG₂_le_B : G₂ ≤ B := by
    calc G₂ = B ⊔ D := hG₂_eq.symm
      _ ≤ N₂ ⊔ (G₂ ⊓ Subgroup.normalizer (Q_G : Set G)) :=
          sup_le hB_le_N₂Q (sup_le le_sup_left hC_le_N₂Q)
      _ ≤ B := sup_le hN₂_le (hsylow_norm_le hq_dvd Q)
  exact hB₂_coat.1 (eq_top_iff.mpr fun x _ ↦ hG₂_le_B x.2)

private lemma tw_not_all_twPCore_eq_bot [Finite G] {G₁ G₂ N₁ N₂ : Subgroup G}
    (hN₁_le : N₁ ≤ G₁ ⊓ G₂) (hN₂_le : N₂ ≤ G₁ ⊓ G₂)
    (hN₁_norm : G₁ ≤ Subgroup.normalizer (N₁ : Set G))
    (hN₂_norm : G₂ ≤ Subgroup.normalizer (N₂ : Set G))
    (hN₂_max : ∀ M : Subgroup G, M ≤ G₁ ⊓ G₂ →
      G₂ ≤ Subgroup.normalizer (M : Set G) → M ≤ N₂)
    (hB₂_coat : IsCoatom ((G₁ ⊓ G₂).subgroupOf G₂))
    (hchar_bot : ∀ C : Subgroup G, C ≤ N₁ ⊓ N₂ →
      (C.subgroupOf (N₁ ⊓ N₂)).Characteristic →
      (G₁ ≤ Subgroup.normalizer (C : Set G) ∨
        G₂ ≤ Subgroup.normalizer (C : Set G)) → C = ⊥)
    (hK_bot : (N₁ ⊓ N₂ : Subgroup G) ≠ ⊥)
    (hpCore_bot : ∀ p : ℕ, p.Prime → twPCoreIn p (N₁ ⊓ N₂) = ⊥) :
    False := by
  classical
  let B := G₁ ⊓ G₂
  let K := N₁ ⊓ N₂
  have hK_le_B : K ≤ B := inf_le_left.trans hN₁_le
  have hB_norm_K := inf_le_normalizer_inf_of_le hN₁_norm hN₂_norm
  let L : Subgroup G := (Subgroup.socle K).map K.subtype
  have hL_le_K : L ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hL_char : (L.subgroupOf K).Characteristic := by
    have heq : L.subgroupOf K = Subgroup.socle K := by
      ext x; simp only [L, Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
        Subtype.coe_inj, exists_eq_right]
    rw [heq]; exact Subgroup.instCharacteristicSocle
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by
    have hK_nt : Nontrivial K := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact hK_bot (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg (fun k : K ↦ k.1) (Subsingleton.elim (⟨x, hx⟩ : K) 1)))
    have hsoc_ne : Subgroup.socle K ≠ ⊥ := Subgroup.socle_ne_bot_of_finite
    apply hsoc_ne
    rw [eq_bot_iff]; intro x hx
    exact (Subgroup.mem_bot (G := K)).mpr
      (Subtype.ext ((Subgroup.mem_bot (G := G)).mp (hbot ▸ (⟨x, hx, rfl⟩ : x.1 ∈ L))))
  have hL_ss : IsSemisimple L := isSemisimple_socle_of_twPCoreIn_eq_bot hpCore_bot
  have hB_norm_L : B ≤ Subgroup.normalizer (L : Set G) :=
    le_normalizer_of_characteristic hL_le_K hL_char hB_norm_K
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  let E₁ : Subgroup G := Finset.univ.sup (fun a : G₁ ↦ L.map (MulAut.conj a.1).toMonoidHom)
  let E₂ : Subgroup G := Finset.univ.sup (fun b : G₂ ↦ L.map (MulAut.conj b.1).toMonoidHom)
  have hL_le_E₁ : L ≤ E₁ :=
    map_conj_one_eq L ▸ Finset.le_sup (f := fun a : G₁ ↦ L.map (MulAut.conj a.1).toMonoidHom)
      (Finset.mem_univ 1)
  have hL_le_E₂ : L ≤ E₂ :=
    map_conj_one_eq L ▸ Finset.le_sup (f := fun b : G₂ ↦ L.map (MulAut.conj b.1).toMonoidHom)
      (Finset.mem_univ 1)
  have hE₁_le_N₁ : E₁ ≤ N₁ := Finset.sup_le fun a _ ↦ by
    have haN₁ : N₁.map (MulAut.conj a.1).toMonoidHom = N₁ :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN₁_norm a.2)
    exact haN₁ ▸ Subgroup.map_mono (hL_le_K.trans inf_le_left)
  have hE₂_le_N₂ : E₂ ≤ N₂ := Finset.sup_le fun b _ ↦ by
    have hbN₂ : N₂.map (MulAut.conj b.1).toMonoidHom = N₂ :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN₂_norm b.2)
    exact hbN₂ ▸ Subgroup.map_mono (hL_le_K.trans inf_le_right)
  have hG₁_norm_E₁ : G₁ ≤ Subgroup.normalizer (E₁ : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro a ha x hx
    have hmap : E₁.map (MulAut.conj a).toMonoidHom ≤ E₁ := by
      rw [Subgroup.map_le_iff_le_comap]
      refine Finset.sup_le fun a₀ _ ↦ Subgroup.map_le_iff_le_comap.mp ?_
      rw [Subgroup.map_map]
      have hc : (MulAut.conj a).toMonoidHom.comp (MulAut.conj a₀.1).toMonoidHom =
          (MulAut.conj (⟨a, ha⟩ * a₀ : G₁).1).toMonoidHom := by
        ext z; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Subgroup.coe_mul]; group
      rw [hc]
      exact Finset.le_sup (f := fun y : G₁ ↦ L.map (MulAut.conj y.1).toMonoidHom)
        (Finset.mem_univ _)
    exact hmap ⟨x, hx, rfl⟩
  have hG₂_norm_E₂ : G₂ ≤ Subgroup.normalizer (E₂ : Set G) := by
    rw [Subgroup.le_normalizer_iff]
    intro b hb x hx
    have hmap : E₂.map (MulAut.conj b).toMonoidHom ≤ E₂ := by
      rw [Subgroup.map_le_iff_le_comap]
      refine Finset.sup_le fun b₀ _ ↦ Subgroup.map_le_iff_le_comap.mp ?_
      rw [Subgroup.map_map]
      have hc : (MulAut.conj b).toMonoidHom.comp (MulAut.conj b₀.1).toMonoidHom =
          (MulAut.conj (⟨b, hb⟩ * b₀ : G₂).1).toMonoidHom := by
        ext z; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Subgroup.coe_mul]; group
      rw [hc]
      exact Finset.le_sup (f := fun y : G₂ ↦ L.map (MulAut.conj y.1).toMonoidHom)
        (Finset.mem_univ _)
    exact hmap ⟨x, hx, rfl⟩
  have hE₁_ss : IsSemisimple E₁ := by
    refine isSemisimple_finset_sup_of_normal Finset.univ
      (fun a : G₁ ↦ L.map (MulAut.conj a.1).toMonoidHom) (H := N₁) ?_ ?_ ?_
    · intro a _
      have haN₁ : N₁.map (MulAut.conj a.1).toMonoidHom = N₁ :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN₁_norm a.2)
      exact haN₁ ▸ Subgroup.map_mono (hL_le_K.trans inf_le_left)
    · intro a _
      have haN₁ : N₁.map (MulAut.conj a.1).toMonoidHom = N₁ :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN₁_norm a.2)
      exact haN₁ ▸ (Subgroup.map_mono (hN₁_le.trans hB_norm_L)).trans
        (Subgroup.le_normalizer_map _)
    · intro a _; exact isSemisimple_map_conj hL_ss a.1
  obtain ⟨S_E₁, hSimpE₁, hCommE₁, hE₁_eq⟩ := hE₁_ss
  have hE₁K_norm_E₁ : E₁ ≤ Subgroup.normalizer ((E₁ ⊓ K : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer ((hE₁_le_N₁.trans hN₁_le).trans hB_norm_K)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hE₁K_le_S : E₁ ⊓ K ≤ S_E₁.sup id := inf_le_left.trans hE₁_eq.le
  have hS_norm_E₁K : S_E₁.sup id ≤ Subgroup.normalizer ((E₁ ⊓ K : Subgroup G) : Set G) :=
    hE₁_eq.symm.le.trans hE₁K_norm_E₁
  obtain ⟨S₁, _, hS₁_sub, _, hE₁K_sup, _, hE₁_split, hE₁K_inf_bot⟩ :=
    normal_split_of_finset hSimpE₁ hCommE₁ hE₁K_le_S hS_norm_E₁K
  have hE₁K_ss : IsSemisimple (E₁ ⊓ K) :=
    ⟨S₁, fun T hT ↦ hSimpE₁ T (hS₁_sub hT),
      fun T₁ h₁ T₂ h₂ hne ↦ hCommE₁ T₁ (hS₁_sub h₁) T₂ (hS₁_sub h₂) hne,
      hE₁K_sup⟩
  have hK_norm_E₁K : K ≤ Subgroup.normalizer ((E₁ ⊓ K : Subgroup G) : Set G) :=
    (le_inf (hK_le_B.trans (inf_le_left.trans hG₁_norm_E₁)) Subgroup.le_normalizer).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hE₁K_eq_L : E₁ ⊓ K = L :=
    le_antisymm (isSemisimple_le_socle_of_normal inf_le_right hK_norm_E₁K hE₁K_ss)
      (le_inf hL_le_E₁ hL_le_K)
  let E₁' : Subgroup G := E₁ ⊓ Subgroup.centralizer (L : Set G)
  have hE₁_eq_sup : E₁ = L ⊔ E₁' := by
    have h := hE₁_split
    rw [← hE₁_eq, hE₁K_eq_L] at h
    exact h
  have hL_inf_E₁' : L ⊓ E₁' = ⊥ := by
    have h := hE₁K_inf_bot
    rw [← hE₁_eq, hE₁K_eq_L] at h
    exact h
  have hE₁'_not_le_N₂ : ¬ E₁' ≤ N₂ := fun hle ↦ by
    have hE₁'_le_K : E₁' ≤ K := le_inf (inf_le_left.trans hE₁_le_N₁) hle
    have hE₁'_le_L : E₁' ≤ L := hE₁K_eq_L ▸ le_inf inf_le_left hE₁'_le_K
    have hE₁_eq_L : E₁ = L :=
      le_antisymm (hE₁_eq_sup ▸ sup_le le_rfl hE₁'_le_L) hL_le_E₁
    exact hL_ne (hchar_bot L hL_le_K hL_char (Or.inl (hE₁_eq_L ▸ hG₁_norm_E₁)))
  have hB_norm_E₁' : B ≤ Subgroup.normalizer (E₁' : Set G) :=
    (le_inf (inf_le_left.trans hG₁_norm_E₁) (le_normalizer_centralizer hB_norm_L)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hE₁'_inf_E₂ : E₁' ⊓ E₂ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxE₁', hxE₂⟩
    have hxK : x ∈ K := ⟨hE₁_le_N₁ hxE₁'.1, hE₂_le_N₂ hxE₂⟩
    have hxL : x ∈ L := hE₁K_eq_L ▸ (⟨hxE₁'.1, hxK⟩ : x ∈ E₁ ⊓ K)
    exact hL_inf_E₁' ▸ (⟨hxL, hxE₁'⟩ : x ∈ L ⊓ E₁')
  have hE₁'_le_C : E₁' ≤ G₂ ⊓ Subgroup.centralizer (E₂ : Set G) :=
    le_inf ((inf_le_left.trans hE₁_le_N₁).trans (hN₁_le.trans inf_le_right)) fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        (comm_of_inf_eq_bot_of_normal
          ((inf_le_left.trans hE₁_le_N₁).trans hN₁_le)
          (hE₂_le_N₂.trans hN₂_le)
          hB_norm_E₁' (inf_le_right.trans hG₂_norm_E₂) hE₁'_inf_E₂ hx hy).symm
  let C := G₂ ⊓ Subgroup.centralizer (E₂ : Set G)
  have hG₂_norm_C : G₂ ≤ Subgroup.normalizer (C : Set G) :=
    (le_inf Subgroup.le_normalizer (le_normalizer_centralizer hG₂_norm_E₂)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hC_not_le_B : ¬ C ≤ B := fun hle ↦
    hE₁'_not_le_N₂ (hE₁'_le_C.trans (hN₂_max C hle hG₂_norm_C))
  have hG₂_eq : B ⊔ C = G₂ :=
    sup_eq_of_isCoatom inf_le_right inf_le_left hB₂_coat hC_not_le_B
  have hG₂_norm_L : G₂ ≤ Subgroup.normalizer (L : Set G) :=
    hG₂_eq ▸ sup_le hB_norm_L
      (inf_le_right.trans ((Subgroup.centralizer_le hL_le_E₂).trans
        (Subgroup.centralizer_le_normalizer _)))
  exact hL_ne (hchar_bot L hL_le_K hL_char (Or.inr hG₂_norm_L))

end ThompsonWielandtHelpers

/-! ### 4. The Thompson–Wielandt theorem -/

/-- **Thompson–Wielandt Theorem (Pure Finite Group Theory)** (Thompson 1970, Wielandt 1971,
Weiss 1979, Fan 1986, van Bon 2007): in a finite group $G$ with subgroups $G_1, G_2$, normal
subgroups $N_i \trianglelefteq G_i$ contained in $B = G_1 \cap G_2$ with $B$ maximal in $G_2$ and
$N_2 = \mathrm{core}_{G_2}(B)$, a conjugating element $g \in G$ satisfying
$g G_1 g^{-1} = G_2$ and $g (N_1 \cap N_2) g^{-1} = N_1 \cap N_2$, and no nontrivial subgroup of
$B$ normalized by both $G_1$ and $G_2$, the intersection $N_1 \cap N_2$ is a $p$-group for some
prime $p$. -/
theorem thompson_wielandt_isPGroup {G : Type*} [Group G] [Finite G]
    {G₁ G₂ N₁ N₂ : Subgroup G} {g : G}
    (hN₁_le : N₁ ≤ G₁ ⊓ G₂) (hN₂_le : N₂ ≤ G₁ ⊓ G₂)
    (hN₁_norm : G₁ ≤ Subgroup.normalizer (N₁ : Set G))
    (hN₂_norm : G₂ ≤ Subgroup.normalizer (N₂ : Set G))
    (hN₂_max : ∀ M : Subgroup G, M ≤ G₁ ⊓ G₂ →
      G₂ ≤ Subgroup.normalizer (M : Set G) → M ≤ N₂)
    (hB₂_coat : IsCoatom ((G₁ ⊓ G₂).subgroupOf G₂))
    (hg_G : G₁.map (MulAut.conj g).toMonoidHom = G₂)
    (hg_K : (N₁ ⊓ N₂).map (MulAut.conj g).toMonoidHom = N₁ ⊓ N₂)
    (hno_common : ∀ H : Subgroup G, H ≤ G₁ ⊓ G₂ →
      G₁ ≤ Subgroup.normalizer (H : Set G) →
      G₂ ≤ Subgroup.normalizer (H : Set G) → H = ⊥) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p (N₁ ⊓ N₂ : Subgroup G) := by
  by_cases hK_bot : (N₁ ⊓ N₂ : Subgroup G) = ⊥
  · refine ⟨2, Nat.prime_two, ?_⟩
    rw [hK_bot]; exact IsPGroup.of_bot
  · have hchar : ∀ C : Subgroup G, C ≤ N₁ ⊓ N₂ →
        (C.subgroupOf (N₁ ⊓ N₂)).Characteristic →
        (G₁ ≤ Subgroup.normalizer (C : Set G) ∨
          G₂ ≤ Subgroup.normalizer (C : Set G)) → C = ⊥ :=
      fun _ hCK hChar hnorm ↦
        tw_char_eq_bot hN₁_le hg_G hg_K hno_common hCK hChar hnorm
    by_contra hall
    refine tw_not_all_twPCore_eq_bot hN₁_le hN₂_le hN₁_norm hN₂_norm hN₂_max hB₂_coat
      hchar hK_bot fun p hp ↦ ?_
    by_contra hne
    exact hall ⟨p, hp, tw_isPGroup_of_twPCore_ne_bot hN₁_le hN₂_le hN₁_norm hN₂_norm
      hN₂_max hB₂_coat hchar
      (fun hq Q ↦ tw_sylow_normalizer_le hN₁_le hN₂_le hN₁_norm hN₂_norm hB₂_coat hchar hq Q)
      hp hne⟩

end Subgroup
