module

public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Commuting
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Subgroup Transporters, Weyl Group Actions, Homogeneous Fixed Points, and Burnside Restriction

Develops subgroup transporters $N(L, H) = \{g \in G \mid g L g^{-1} \le H\}$, commuting normalizer
actions, Weyl group actions on fixed-point and exact-isotropy strata, homogeneous fixed-point
bijections and homeomorphisms $(G/H)^L \simeq_t H \backslash N(L, H)$, the subconjugate-count bridge
$|N_G(H) \backslash N(L, H)| = n(L, H)$, double-coset partitions of $N(L, H)$, pullback actions
along group homomorphisms, and Burnside ring restriction `BurnsideRing.restrictHom`.
-/

@[expose] public section

open scoped Pointwise

private lemma conj_smul_eq_self_iff {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    MulAut.conj g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) :=
  Subgroup.conjAct_pointwise_smul_iff

/-! ### Subgroup transporters and commuting normalizer actions -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- The subgroup transporter $N(L, H) = \{g \in G \mid g L g^{-1} \le H\}$. -/
def transporter (L H : Subgroup G) : Set G := {g : G | MulAut.conj g • L ≤ H}

/-- Unfolding lemma for `Subgroup.transporter`. -/
lemma transporter_def (L H : Subgroup G) : transporter L H = {g : G | MulAut.conj g • L ≤ H} := rfl

@[simp, grind =] lemma mem_transporter_iff {L H : Subgroup G} {g : G} :
    g ∈ transporter L H ↔ MulAut.conj g • L ≤ H := Iff.rfl

/-- Elementwise characterization: $g \in N(L, H)$ iff $g l g^{-1} \in H$ for all $l \in L$. -/
lemma mem_transporter_iff_forall {L H : Subgroup G} {g : G} :
    g ∈ transporter L H ↔ ∀ l ∈ L, g * l * g⁻¹ ∈ H := by
  refine ⟨fun hg l hl ↦ hg (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr ?_), fun hg x hx ↦ ?_⟩
  · change g⁻¹ * (g * l * g⁻¹) * g ∈ L; simpa [mul_assoc] using hl
  · simpa [MulAut.conj_apply, mul_assoc] using
      hg ((MulAut.conj g)⁻¹ • x) (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx)

/-- Inverse-conjugation form: $g \in N(L, H)$ iff $L \le g^{-1} H g$. -/
lemma mem_transporter_iff_le_conj_inv {L H : Subgroup G} {g : G} :
    g ∈ transporter L H ↔ L ≤ MulAut.conj g⁻¹ • H := by
  rw [mem_transporter_iff, ← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹),
    ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

lemma one_mem_transporter_iff {L H : Subgroup G} :
    (1 : G) ∈ transporter L H ↔ L ≤ H := by simp [mem_transporter_iff]

/-- The transporter $N(L, H)$ is nonempty iff $L$ is subconjugate to $H$. -/
theorem transporter_nonempty_iff_isSubconjugate {L H : Subgroup G} :
    (transporter L H).Nonempty ↔ IsSubconjugate L H := Iff.rfl

/-- The normalizer $N_G(H)$ is always contained in the self-transporter $N(H, H)$. -/
lemma normalizer_subset_transporter_self (H : Subgroup G) :
    (normalizer (H : Set G) : Set G) ⊆ transporter H H := fun _ hg ↦
  (conj_smul_eq_self_iff.mpr hg).le

/-- For any finite subgroup $H \le G$, the self-transporter $N(H, H)$ equals $N_G(H)$. -/
@[simp, grind =] theorem transporter_self_eq_normalizer (H : Subgroup G) [Finite H] :
    transporter H H = (normalizer (H : Set G) : Set G) := by
  ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ normalizer_subset_transporter_self H hg⟩
  have hcard : Nat.card H = Nat.card ↥(MulAut.conj g • H) := IsConjugate.card_eq ⟨g, rfl⟩
  exact conj_smul_eq_self_iff.mp (Subgroup.eq_of_le_of_card_ge hg hcard.le)

/-- Left multiplication by $n \in N_G(H)$ preserves $N(L, H)$. -/
lemma normalizer_mul_mem_transporter {L H : Subgroup G} {n g : G}
    (hn : n ∈ normalizer (H : Set G)) (hg : g ∈ transporter L H) : n * g ∈ transporter L H := by
  rw [mem_transporter_iff, map_mul, mul_smul]
  exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg).trans
    (conj_smul_eq_self_iff.mpr hn).le

/-- Right multiplication by $n \in N_G(L)$ preserves $N(L, H)$. -/
lemma mul_normalizer_mem_transporter {L H : Subgroup G} {g n : G}
    (hg : g ∈ transporter L H) (hn : n ∈ normalizer (L : Set G)) : g * n ∈ transporter L H := by
  rw [mem_transporter_iff, map_mul, mul_smul, conj_smul_eq_self_iff.mpr hn]; exact hg

/-- Left multiplication by $h \in H$ preserves $N(L, H)$. -/
lemma mul_mem_transporter_of_mem_left {L H : Subgroup G} {h g : G}
    (hh : h ∈ H) (hg : g ∈ transporter L H) : h * g ∈ transporter L H :=
  normalizer_mul_mem_transporter (Subgroup.le_normalizer hh) hg

/-- Left translation action of $N_G(H)$ on the transporter $N(L, H)$. -/
instance instMulActionNormalizerTransporter (L H : Subgroup G) :
    MulAction (normalizer (H : Set G)) (transporter L H) where
  smul n g := ⟨(n : G) * (g : G), normalizer_mul_mem_transporter n.2 g.2⟩
  one_smul g := Subtype.ext (one_mul (g : G))
  mul_smul n₁ n₂ g := Subtype.ext (mul_assoc (n₁ : G) (n₂ : G) (g : G))

@[simp, grind =] lemma coe_smul_normalizer_transporter {L H : Subgroup G}
    (n : normalizer (H : Set G)) (g : transporter L H) :
    ((n • g : transporter L H) : G) = (n : G) * (g : G) := rfl

/-- Left translation action of $H$ on the transporter $N(L, H)$. -/
instance instMulActionLeftTransporter (L H : Subgroup G) :
    MulAction H (transporter L H) where
  smul h g := ⟨(h : G) * (g : G), mul_mem_transporter_of_mem_left h.2 g.2⟩
  one_smul g := Subtype.ext (one_mul (g : G))
  mul_smul h₁ h₂ g := Subtype.ext (mul_assoc (h₁ : G) (h₂ : G) (g : G))

@[simp, grind =] lemma coe_smul_left_transporter {L H : Subgroup G} (h : H) (g : transporter L H) :
    ((h • g : transporter L H) : G) = (h : G) * (g : G) := rfl

/-- Right-inverse translation action $n \star g = g n^{-1}$ of $N_G(L)$ on $N(L, H)$, kept opt-in
(`@[instance_reducible] def`) to avoid conflicting with left $N_G(H)$-translation when $L = H$. -/
@[instance_reducible] def transporterRightInvMulAction (L H : Subgroup G) :
    MulAction (normalizer (L : Set G)) (transporter L H) where
  smul n g := ⟨(g : G) * (n : G)⁻¹, mul_normalizer_mem_transporter g.2 (inv_mem n.2)⟩
  one_smul g := Subtype.ext (by change (g : G) * (1 : G)⁻¹ = (g : G); simp)
  mul_smul n₁ n₂ g := Subtype.ext (by
    change (g : G) * ((n₁ : G) * (n₂ : G))⁻¹ = (g : G) * (n₂ : G)⁻¹ * (n₁ : G)⁻¹; simp [mul_assoc])

/-- Evaluation of `Subgroup.transporterRightInvMulAction` on underlying group elements. -/
lemma coe_transporterRightInvMulAction_smul (L H : Subgroup G)
    (n : normalizer (L : Set G)) (g : transporter L H) :
    ((@SMul.smul (normalizer (L : Set G)) (transporter L H)
      (transporterRightInvMulAction L H).toSMul n g) : G) = (g : G) * (n : G)⁻¹ := rfl

/-- Left $N_G(H)$-translation and right-inverse $N_G(L)$-translation commute on $N(L, H)$. -/
theorem transporterRightInvSMulCommClass (L H : Subgroup G) :
    @SMulCommClass (normalizer (H : Set G)) (normalizer (L : Set G)) (transporter L H)
      _ (transporterRightInvMulAction L H).toSMul :=
  let _ := transporterRightInvMulAction L H
  { smul_comm := fun n₁ n₂ g ↦ Subtype.ext (mul_assoc (n₁ : G) (g : G) (n₂ : G)⁻¹).symm }

/-- Descended left action of $W(L) = N_G(L) / L$ on $H \backslash N(L, H)$ via
$(n L) \cdot [g]_H = [g n^{-1}]_H$. -/
instance instMulActionWeylGroupTransporterQuotient (L H : Subgroup G) :
    MulAction L.WeylGroup (MulAction.orbitRel.Quotient H (transporter L H)) where
  smul w q := Quotient.liftOn₂' w q
    (fun (n : normalizer (L : Set G)) (g : transporter L H) ↦
      Quotient.mk (MulAction.orbitRel H (transporter L H))
        ⟨(g : G) * (n : G)⁻¹, mul_normalizer_mem_transporter g.2 (inv_mem n.2)⟩)
    (fun n₁ g₁ n₂ g₂ hn ⟨h, hh⟩ ↦ Quotient.sound <| by
      have hn' := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hn)
      have hval : (h : G) * (g₂ : G) = (g₁ : G) := congrArg Subtype.val hh
      refine ⟨⟨(h : G) * ((g₂ : G) * ((n₁ : G)⁻¹ * (n₂ : G)) * (g₂ : G)⁻¹),
        H.mul_mem h.2 (mem_transporter_iff_forall.mp g₂.2 _ hn')⟩, Subtype.ext ?_⟩
      change (h : G) * ((g₂ : G) * ((n₁ : G)⁻¹ * (n₂ : G)) * (g₂ : G)⁻¹) *
          ((g₂ : G) * (n₂ : G)⁻¹) = (g₁ : G) * (n₁ : G)⁻¹
      rw [← hval]; group)
  one_smul q := Quotient.inductionOn' q fun _ ↦ congrArg (Quotient.mk _) (Subtype.ext (by simp))
  mul_smul w₁ w₂ q := Quotient.inductionOn' w₁ fun _ ↦ Quotient.inductionOn' w₂ fun _ ↦
    Quotient.inductionOn' q fun _ ↦ congrArg (Quotient.mk _) (Subtype.ext (by simp [mul_assoc]))

@[simp, grind =] lemma smul_weylGroup_transporterQuotient_mk {L H : Subgroup G}
    (n : normalizer (L : Set G)) (g : transporter L H) :
    (n : L.WeylGroup) • Quotient.mk (MulAction.orbitRel H (transporter L H)) g =
      Quotient.mk (MulAction.orbitRel H (transporter L H))
        ⟨(g : G) * (n : G)⁻¹, mul_normalizer_mem_transporter g.2 (inv_mem n.2)⟩ := rfl

end Subgroup

/-! ### Weyl group actions on fixed-point, exact-isotropy, and orbit-type strata -/

namespace MulAction

variable {G : Type*} [Group G]

/-- The orbit-type stratum $X_{(H)} = \{x \in X \mid (G_x) = (H)\}$. -/
def orbitTypeSet (H : Subgroup G) (X : Type*) [MulAction G X] : Set X :=
  {x : X | OrbitType.mk (stabilizer G x) = OrbitType.mk H}

/-- Unfolding lemma for `MulAction.orbitTypeSet`. -/
lemma orbitTypeSet_def (H : Subgroup G) (X : Type*) [MulAction G X] :
    orbitTypeSet H X = {x : X | OrbitType.mk (stabilizer G x) = OrbitType.mk H} := rfl

@[simp, grind =] lemma mem_orbitTypeSet_iff {H : Subgroup G} {X : Type*} [MulAction G X] {x : X} :
    x ∈ orbitTypeSet H X ↔ OrbitType.mk (stabilizer G x) = OrbitType.mk H := Iff.rfl

/-- Every point of exact isotropy $H$ lies in the orbit-type stratum $X_{(H)}$. -/
lemma exactIsotropySet_subset_orbitTypeSet (H : Subgroup G) (X : Type*) [MulAction G X] :
    exactIsotropySet H X ⊆ orbitTypeSet H X :=
  fun _ hx ↦ by rw [mem_orbitTypeSet_iff, mem_exactIsotropySet_iff.mp hx]

/-- Restricted left $G$-action on the orbit-type stratum $X_{(H)}$. -/
instance instMulActionOrbitTypeSet (H : Subgroup G) (X : Type*) [MulAction G X] :
    MulAction G (orbitTypeSet H X) where
  smul g x := ⟨g • x.1, by
    rw [mem_orbitTypeSet_iff, stabilizer_smul_eq, OrbitType.mk_conj_smul]; exact x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.1)

@[simp, grind =] lemma coe_smul_orbitTypeSet {H : Subgroup G} {X : Type*} [MulAction G X]
    (g : G) (x : orbitTypeSet H X) : ((g • x : orbitTypeSet H X) : X) = g • x.1 := rfl

/-- Left action of the normalizer $N_G(H)$ on the exact isotropy stratum $X_H$. -/
instance instMulActionNormalizerExactIsotropySet (H : Subgroup G) (X : Type*) [MulAction G X] :
    MulAction (Subgroup.normalizer (H : Set G)) (exactIsotropySet H X) where
  smul n x := ⟨(n : G) • x.1, by
    rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, mem_exactIsotropySet_iff.mp x.2,
      conj_smul_eq_self_iff.mpr n.2]⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul n₁ n₂ x := Subtype.ext (mul_smul (n₁ : G) (n₂ : G) x.1)

@[simp, grind =] lemma coe_smul_normalizer_exactIsotropySet {H : Subgroup G} {X : Type*}
    [MulAction G X] (n : Subgroup.normalizer (H : Set G)) (x : exactIsotropySet H X) :
    ((n • x : exactIsotropySet H X) : X) = (n : G) • x.1 := rfl

/-- Left action of the Weyl group $W(H) = N_G(H)/H$ on the fixed-point set $X^H$. -/
instance instMulActionWeylGroupFixedPointsSet (H : Subgroup G) (X : Type*) [MulAction G X] :
    MulAction H.WeylGroup (fixedPointsSet H X) where
  smul w x := Quotient.liftOn' w
    (fun n : Subgroup.normalizer (H : Set G) ↦ ⟨(n : G) • x.1, by
      rw [mem_fixedPointsSet_iff_le_stabilizer, stabilizer_smul_eq]
      exact (conj_smul_eq_self_iff.mpr n.2).symm.le.trans
        (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
          (mem_fixedPointsSet_iff_le_stabilizer.mp x.2))⟩)
    (fun n₁ n₂ h ↦ Subtype.ext <| by
      have hfix : ((n₁ : G)⁻¹ * (n₂ : G)) • x.1 = x.1 :=
        x.2 _ (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h))
      simpa [← mul_smul] using congrArg ((n₁ : G) • ·) hfix.symm)
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul w₁ w₂ x := Quotient.inductionOn' w₁ fun n₁ ↦ Quotient.inductionOn' w₂ fun n₂ ↦
    Subtype.ext (mul_smul (n₁ : G) (n₂ : G) x.1)

@[simp, grind =] lemma coe_smul_weylGroup_fixedPointsSet {H : Subgroup G} {X : Type*}
    [MulAction G X] (n : Subgroup.normalizer (H : Set G)) (x : fixedPointsSet H X) :
    (((n : H.WeylGroup) • x : fixedPointsSet H X) : X) = (n : G) • x.1 := rfl

/-- Left action of the Weyl group $W(H) = N_G(H)/H$ on the exact isotropy stratum $X_H$. -/
instance instMulActionWeylGroupExactIsotropySet (H : Subgroup G) (X : Type*) [MulAction G X] :
    MulAction H.WeylGroup (exactIsotropySet H X) where
  smul w x := Quotient.liftOn' w (fun n : Subgroup.normalizer (H : Set G) ↦ n • x)
    (fun n₁ n₂ h ↦ Subtype.ext <| by
      have hfix : ((n₁ : G)⁻¹ * (n₂ : G)) • x.1 = x.1 := (mem_exactIsotropySet_iff.mp x.2).ge
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h))
      simpa [← mul_smul] using congrArg ((n₁ : G) • ·) hfix.symm)
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul w₁ w₂ x := Quotient.inductionOn' w₁ fun n₁ ↦ Quotient.inductionOn' w₂ fun n₂ ↦
    Subtype.ext (mul_smul (n₁ : G) (n₂ : G) x.1)

@[simp, grind =] lemma coe_smul_weylGroup_exactIsotropySet {H : Subgroup G} {X : Type*}
    [MulAction G X] (n : Subgroup.normalizer (H : Set G)) (x : exactIsotropySet H X) :
    (((n : H.WeylGroup) • x : exactIsotropySet H X) : X) = (n : G) • x.1 := rfl

/-- The Weyl group $W(H) = N_G(H)/H$ acts freely on the exact isotropy stratum $X_H$. -/
instance instIsCancelSMulWeylGroupExactIsotropySet (H : Subgroup G) (X : Type*) [MulAction G X] :
    IsCancelSMul H.WeylGroup (exactIsotropySet H X) where
  right_cancel' w₁ w₂ x hw := by
    induction w₁ using Quotient.inductionOn' with | h n₁ =>
    induction w₂ using Quotient.inductionOn' with | h n₂ =>
    have hval : (n₁ : G) • x.1 = (n₂ : G) • x.1 := congrArg Subtype.val hw
    have hstab : (n₁ : G)⁻¹ * (n₂ : G) ∈ stabilizer G x.1 := by
      rw [mem_stabilizer_iff, mul_smul, ← hval, inv_smul_smul]
    rw [mem_exactIsotropySet_iff.mp x.2] at hstab
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr hstab))

/-- Canonical bijection $X_H / N_G(H) \simeq X_{(H)} / G$ via $X_H \hookrightarrow X_{(H)}$. -/
noncomputable def exactIsotropyQuotientEquivOrbitTypeQuotient (H : Subgroup G) (X : Type*)
    [MulAction G X] :
    orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (exactIsotropySet H X) ≃
      orbitRel.Quotient G (orbitTypeSet H X) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x : exactIsotropySet H X ↦ Quotient.mk (orbitRel G (orbitTypeSet H X))
        ⟨x.1, exactIsotropySet_subset_orbitTypeSet H X x.2⟩)
      fun _ _ ⟨n, hn⟩ ↦
        Quotient.sound ⟨(n : G), Subtype.ext (by simpa using congrArg Subtype.val hn)⟩)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | h x₁ =>
      induction q₂ using Quotient.inductionOn with | h x₂ =>
      rcases Quotient.exact hq with ⟨g, hg⟩
      have hval : g • x₂.1 = x₁.1 := congrArg Subtype.val hg
      have hn : g ∈ Subgroup.normalizer (H : Set G) := conj_smul_eq_self_iff.mp <| by
        have hs := stabilizer_smul_eq g x₂.1
        rw [mem_exactIsotropySet_iff.mp x₂.2, hval, mem_exactIsotropySet_iff.mp x₁.2] at hs
        exact hs.symm
      exact Quotient.sound ⟨⟨g, hn⟩, Subtype.ext hval⟩,
     fun q ↦ by
      induction q using Quotient.inductionOn with | h y =>
      rcases OrbitType.mk_eq_mk_iff.mp y.2 with ⟨g, hg⟩
      exact ⟨Quotient.mk _ ⟨g • y.1, by rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, hg]⟩,
        Quotient.sound ⟨g, Subtype.ext rfl⟩⟩⟩

@[simp, grind =] lemma exactIsotropyQuotientEquivOrbitTypeQuotient_mk (H : Subgroup G) (X : Type*)
    [MulAction G X] (x : exactIsotropySet H X) :
    exactIsotropyQuotientEquivOrbitTypeQuotient H X
        (Quotient.mk (orbitRel (Subgroup.normalizer (H : Set G)) (exactIsotropySet H X)) x) =
      Quotient.mk (orbitRel G (orbitTypeSet H X))
        ⟨x.1, exactIsotropySet_subset_orbitTypeSet H X x.2⟩ := rfl

/-- Canonical bijection identifying $X_{(H)} / G$ with the fiber of $G$-orbits of type $(H)$. -/
noncomputable def orbitTypeQuotientEquivOrbitFiber (H : Subgroup G) (X : Type*) [MulAction G X] :
    orbitRel.Quotient G (orbitTypeSet H X) ≃
      {q : orbitRel.Quotient G X // orbitTypeOfOrbit q = OrbitType.mk H} :=
  Equiv.ofBijective
    (Quotient.lift (fun x : orbitTypeSet H X ↦ ⟨Quotient.mk (orbitRel G X) x.1, x.2⟩)
      fun _ _ ⟨g, hg⟩ ↦ Subtype.ext (Quotient.sound ⟨g, congrArg Subtype.val hg⟩))
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | h x₁ =>
      induction q₂ using Quotient.inductionOn with | h x₂ =>
      rcases Quotient.exact (congrArg Subtype.val hq) with ⟨g, hg⟩
      exact Quotient.sound ⟨g, Subtype.ext hg⟩,
     fun ⟨q, hq⟩ ↦ by
      induction q using Quotient.inductionOn with | h x => exact ⟨Quotient.mk _ ⟨x, hq⟩, rfl⟩⟩

@[simp, grind =] lemma orbitTypeQuotientEquivOrbitFiber_mk (H : Subgroup G) (X : Type*)
    [MulAction G X] (x : orbitTypeSet H X) :
    orbitTypeQuotientEquivOrbitFiber H X (Quotient.mk (orbitRel G (orbitTypeSet H X)) x) =
      ⟨Quotient.mk (orbitRel G X) x.1, x.2⟩ := rfl

/-- The cardinality of $X_{(H)} / G$ equals `MulAction.orbitCount X (OrbitType.mk H)`. -/
theorem card_orbitTypeQuotient_eq_orbitCount (H : Subgroup G) (X : Type*) [MulAction G X] :
    Nat.card (orbitRel.Quotient G (orbitTypeSet H X)) = orbitCount X (OrbitType.mk H) :=
  (Nat.card_congr (orbitTypeQuotientEquivOrbitFiber H X)).trans (orbitCount_def X _).symm

/-- The cardinality of $X_H / N_G(H)$ equals `MulAction.orbitCount X (OrbitType.mk H)`. -/
theorem card_exactIsotropyQuotient_eq_orbitCount (H : Subgroup G) (X : Type*) [MulAction G X] :
    Nat.card (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (exactIsotropySet H X)) =
      orbitCount X (OrbitType.mk H) :=
  (Nat.card_congr (exactIsotropyQuotientEquivOrbitTypeQuotient H X)).trans
    (card_orbitTypeQuotient_eq_orbitCount H X)

/-- For any $G$-set $X$ and subgroup $H \le G$, $|X_{(H)} / G| = |X_H / N_G(H)|$. -/
theorem card_orbitTypeQuotient_eq_card_exactIsotropyQuotient (H : Subgroup G) (X : Type*)
    [MulAction G X] :
    Nat.card (orbitRel.Quotient G (orbitTypeSet H X)) =
      Nat.card (orbitRel.Quotient (Subgroup.normalizer (H : Set G)) (exactIsotropySet H X)) :=
  (Nat.card_congr (exactIsotropyQuotientEquivOrbitTypeQuotient H X)).symm

/-! ### Homogeneous fixed-point bijection and homeomorphism -/

/-- A left coset $g H \in G / H$ is fixed by $L$ iff $g^{-1} \in N(L, H)$. -/
lemma mk_mem_fixedPointsSet_quotient_iff {L H : Subgroup G} {g : G} :
    (g : G ⧸ H) ∈ fixedPointsSet L (G ⧸ H) ↔ g⁻¹ ∈ Subgroup.transporter L H := by
  rw [mem_fixedPointsSet_iff_le_stabilizer, stabilizer_quotient_mk,
    Subgroup.mem_transporter_iff_le_conj_inv, inv_inv]

/-- Canonical $W(L)$-equivariant bijection $(G / H)^L \simeq H \backslash N(L, H)$ sending
$g H \mapsto [g^{-1}]_H$, with inverse $[t]_H \mapsto t^{-1} H$. -/
noncomputable def fixedPointsQuotientEquivTransporterQuotient (L H : Subgroup G) :
    fixedPointsSet L (G ⧸ H) ≃ orbitRel.Quotient H (Subgroup.transporter L H) :=
  (Equiv.ofBijective
    (Quotient.lift (s := orbitRel H (Subgroup.transporter L H))
      (fun t : Subgroup.transporter L H ↦
        ⟨QuotientGroup.mk (t : G)⁻¹, mk_mem_fixedPointsSet_quotient_iff.mpr (by simp [t.2])⟩)
      fun t₁ t₂ ⟨h, hh⟩ ↦ Subtype.ext <| by
        change QuotientGroup.mk (t₁ : G)⁻¹ = QuotientGroup.mk (t₂ : G)⁻¹
        have hval : (h : G) * (t₂ : G) = (t₁ : G) := congrArg Subtype.val hh
        rw [QuotientGroup.eq, inv_inv, ← hval, mul_inv_cancel_right]; exact h.2)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | h t₁ =>
      induction q₂ using Quotient.inductionOn with | h t₂ =>
      have hmem : (t₁ : G) * (t₂ : G)⁻¹ ∈ H := by
        simpa using QuotientGroup.eq.mp (congrArg Subtype.val hq)
      exact Quotient.sound ⟨⟨(t₁ : G) * (t₂ : G)⁻¹, hmem⟩, Subtype.ext (by simp [mul_assoc])⟩,
     fun ⟨q, hq⟩ ↦ by
      induction q using QuotientGroup.induction_on with | H g =>
      refine ⟨Quotient.mk _ ⟨g⁻¹, mk_mem_fixedPointsSet_quotient_iff.mp hq⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (g⁻¹)⁻¹ = (g : G ⧸ H); simp⟩).symm

@[simp, grind =] lemma coe_fixedPointsQuotientEquivTransporterQuotient_symm_mk {L H : Subgroup G}
    (t : Subgroup.transporter L H) :
    ((fixedPointsQuotientEquivTransporterQuotient L H).symm
      (Quotient.mk (orbitRel H (Subgroup.transporter L H)) t) : G ⧸ H) =
      QuotientGroup.mk (t : G)⁻¹ := rfl

@[simp, grind =] lemma fixedPointsQuotientEquivTransporterQuotient_mk {L H : Subgroup G} {g : G}
    (hg : (g : G ⧸ H) ∈ fixedPointsSet L (G ⧸ H)) :
    fixedPointsQuotientEquivTransporterQuotient L H ⟨(g : G ⧸ H), hg⟩ =
      Quotient.mk (orbitRel H (Subgroup.transporter L H))
        ⟨g⁻¹, mk_mem_fixedPointsSet_quotient_iff.mp hg⟩ :=
  (Equiv.eq_symm_apply _).mp (Subtype.ext (by change (g : G ⧸ H) = QuotientGroup.mk (g⁻¹)⁻¹; simp))

/-- The canonical bijection $(G / H)^L \simeq H \backslash N(L, H)$ is $W(L)$-equivariant. -/
theorem isEquivariant_fixedPointsQuotientEquivTransporterQuotient (L H : Subgroup G) :
    IsEquivariant L.WeylGroup (fixedPointsQuotientEquivTransporterQuotient L H) := by
  intro w x
  induction w using Quotient.inductionOn' with | h n =>
  rcases x with ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with | H g =>
  have hng : (((n : G) * g : G) : G ⧸ H) ∈ fixedPointsSet L (G ⧸ H) :=
    ((n : L.WeylGroup) • (⟨(g : G ⧸ H), hq⟩ : fixedPointsSet L (G ⧸ H))).2
  have hsmul : (n : L.WeylGroup) • (⟨(g : G ⧸ H), hq⟩ : fixedPointsSet L (G ⧸ H)) =
      ⟨(((n : G) * g : G) : G ⧸ H), hng⟩ := Subtype.ext rfl
  change fixedPointsQuotientEquivTransporterQuotient L H ((n : L.WeylGroup) • _) =
    (n : L.WeylGroup) • fixedPointsQuotientEquivTransporterQuotient L H _
  rw [hsmul, fixedPointsQuotientEquivTransporterQuotient_mk,
    fixedPointsQuotientEquivTransporterQuotient_mk, Subgroup.smul_weylGroup_transporterQuotient_mk]
  exact congrArg (Quotient.mk _) (Subtype.ext (mul_inv_rev (n : G) g))

/-- For any topological group $G$, equipping $(G / H)^L \subseteq G / H$ with the subspace topology
and $H \backslash N(L, H)$ with the quotient topology upgrades
`MulAction.fixedPointsQuotientEquivTransporterQuotient` to a $W(L)$-equivariant homeomorphism. -/
noncomputable def fixedPointsQuotientHomeomorphTransporterQuotient [TopologicalSpace G]
    [IsTopologicalGroup G] (L H : Subgroup G) :
    fixedPointsSet L (G ⧸ H) ≃ₜ orbitRel.Quotient H (Subgroup.transporter L H) where
  toEquiv := fixedPointsQuotientEquivTransporterQuotient L H
  continuous_toFun := by
    let f : G → G ⧸ H := QuotientGroup.mk ∘ Homeomorph.inv G
    have hf : IsOpenQuotientMap f :=
      QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap
    let ψ : Subgroup.transporter L H → fixedPointsSet L (G ⧸ H) := fun t ↦
      (fixedPointsQuotientEquivTransporterQuotient L H).symm (Quotient.mk _ t)
    have hψ_open : IsOpenQuotientMap ψ := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, Continuous.subtype_mk
        (QuotientGroup.continuous_mk.comp (continuous_inv.comp continuous_subtype_val)) _,
        fun U hU ↦ ?_⟩
      · induction q using QuotientGroup.induction_on with | H g =>
        refine ⟨⟨g⁻¹, mk_mem_fixedPointsSet_quotient_iff.mp hq⟩, Subtype.ext ?_⟩
        change QuotientGroup.mk (g⁻¹)⁻¹ = (g : G ⧸ H); simp
      · rw [isOpen_induced_iff] at hU ⊢; rcases hU with ⟨V, hV, rfl⟩
        refine ⟨f '' V, hf.isOpenMap V hV, ?_⟩
        ext ⟨q, hq⟩; induction q using QuotientGroup.induction_on with | H g =>
        simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
        refine ⟨fun ⟨x, hxV, hxg⟩ ↦ ?_, fun ⟨x, _, hxV, hψx⟩ ↦ ⟨x, hxV, congrArg Subtype.val hψx⟩⟩
        have hfx : QuotientGroup.mk x⁻¹ = (g : G ⧸ H) := hxg
        have hmem := mk_mem_fixedPointsSet_quotient_iff.mp (hfx.symm ▸ hq)
        exact ⟨x, by rwa [inv_inv] at hmem, hxV, Subtype.ext hxg⟩
    rw [← hψ_open.continuous_comp_iff, show (fixedPointsQuotientEquivTransporterQuotient L H).toFun
      ∘ ψ = Quotient.mk _ from funext fun _ ↦
        (fixedPointsQuotientEquivTransporterQuotient L H).apply_symm_apply _]
    exact continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ (Continuous.subtype_mk
    (QuotientGroup.continuous_mk.comp (continuous_inv.comp continuous_subtype_val)) _)

@[simp] lemma fixedPointsQuotientHomeomorphTransporterQuotient_toEquiv [TopologicalSpace G]
    [IsTopologicalGroup G] (L H : Subgroup G) :
    (fixedPointsQuotientHomeomorphTransporterQuotient L H).toEquiv =
      fixedPointsQuotientEquivTransporterQuotient L H := rfl

end MulAction

/-! ### Subconjugate count bridge and double-coset decomposition of transporters -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- Canonical bijection $N_G(H) \backslash N(L, H) \simeq \{K \le G \mid (K) = (H) \land L \le K\}$
sending $[g]_{N_G(H)} \mapsto g^{-1} H g$. -/
noncomputable def transporterNormalizerQuotientEquiv (L H : Subgroup G) :
    MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H) ≃
      {K : Subgroup G | IsConjugate K H ∧ L ≤ K} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : transporter L H ↦ ⟨MulAut.conj (g : G)⁻¹ • H,
        ⟨⟨(g : G), by simp [← mul_smul]⟩, mem_transporter_iff_le_conj_inv.mp g.2⟩⟩)
      fun g₁ g₂ ⟨n, hn⟩ ↦ Subtype.ext <| by
        have hval : (n : G) * (g₂ : G) = (g₁ : G) := congrArg Subtype.val hn
        dsimp; rw [← hval, mul_inv_rev, map_mul, mul_smul, conj_smul_eq_self_iff.mpr (inv_mem n.2)])
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with | h g₁ =>
      induction q₂ using Quotient.inductionOn with | h g₂ =>
      have heq : MulAut.conj (g₁ : G)⁻¹ • H = MulAut.conj (g₂ : G)⁻¹ • H := congrArg Subtype.val hq
      have hn : (g₁ : G) * (g₂ : G)⁻¹ ∈ normalizer (H : Set G) := by
        rw [← conj_smul_eq_self_iff, map_mul, mul_smul, ← heq, ← mul_smul,
          ← map_mul, mul_inv_cancel, map_one, one_smul]
      exact Quotient.sound ⟨⟨(g₁ : G) * (g₂ : G)⁻¹, hn⟩, Subtype.ext (by simp [mul_assoc])⟩,
     fun ⟨K, ⟨g, hg⟩, hle⟩ ↦ by
      subst hg
      exact ⟨Quotient.mk _ ⟨g, Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle⟩,
        Subtype.ext (by simp [← mul_smul])⟩⟩

@[simp, grind =] lemma coe_transporterNormalizerQuotientEquiv_mk {L H : Subgroup G}
    (g : transporter L H) :
    ((transporterNormalizerQuotientEquiv L H
      (Quotient.mk (MulAction.orbitRel (normalizer (H : Set G)) (transporter L H)) g)) :
      Subgroup G) = MulAut.conj (g : G)⁻¹ • H := rfl

/-- The cardinality $|N_G(H) \backslash N(L, H)|$ equals $n(L, H)$. -/
theorem card_transporterNormalizerQuotient_eq_subconjugateCount (L H : Subgroup G) :
    Nat.card (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H)) =
      OrbitType.subconjugateCount (OrbitType.mk L) (OrbitType.mk H) := by
  rw [OrbitType.subconjugateCount_mk]
  exact Nat.card_congr ((transporterNormalizerQuotientEquiv L H).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp [OrbitType.mk_eq_mk_iff]))

/-- Every $(N_G(H), N_G(L))$-double coset of $g \in N(L, H)$ lies inside $N(L, H)$. -/
lemma doubleCoset_subset_transporter {L H : Subgroup G} {g : G} (hg : g ∈ transporter L H) :
    DoubleCoset.doubleCoset g (normalizer (H : Set G)) (normalizer (L : Set G)) ⊆
      transporter L H := by
  rintro x hx; rcases DoubleCoset.mem_doubleCoset.mp hx with ⟨n₁, hn₁, n₂, hn₂, rfl⟩
  exact mul_normalizer_mem_transporter (normalizer_mul_mem_transporter hn₁ hg) hn₂

/-- The double-orbit quotient $N_G(H) \backslash N(L, H) / N_G(L)$. -/
abbrev transporterDoubleCosetQuotient (L H : Subgroup G) : Type _ :=
  @MulAction.DoubleOrbitQuotient (normalizer (H : Set G)) (normalizer (L : Set G))
    (transporter L H) _ _ _ (transporterRightInvMulAction L H)
    (transporterRightInvSMulCommClass L H)

/-- The transporter $N(L, H)$ is the union of the $(N_G(H), N_G(L))$-double cosets indexed by
`Subgroup.transporterDoubleCosetQuotient L H`. -/
theorem transporter_eq_iUnion_doubleCoset (L H : Subgroup G) :
    transporter L H =
      ⋃ q : transporterDoubleCosetQuotient L H,
        DoubleCoset.doubleCoset (Quotient.out q : transporter L H).1
          (normalizer (H : Set G)) (normalizer (L : Set G)) := by
  let _ := transporterRightInvMulAction L H
  let _ := transporterRightInvSMulCommClass L H
  ext x
  refine ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨Quotient.mk _ ⟨x, hx⟩, ?_⟩, fun hx ↦ ?_⟩
  · have hrel : MulAction.doubleOrbitRel (normalizer (H : Set G)) (normalizer (L : Set G))
        (transporter L H) (Quotient.out (Quotient.mk _ ⟨x, hx⟩)) ⟨x, hx⟩ :=
      Quotient.exact (Quotient.out_eq _)
    rcases MulAction.doubleOrbitRel_iff.mp hrel with ⟨n₁, n₂, hEq⟩
    have hval : (n₁ : G) * ((Quotient.out (Quotient.mk _ ⟨x, hx⟩) : transporter L H).1 *
        (n₂ : G)⁻¹) = x := congrArg Subtype.val hEq
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨(n₁ : G), n₁.2, (n₂ : G)⁻¹, inv_mem n₂.2, hval.symm.trans (mul_assoc _ _ _).symm⟩
  · rcases Set.mem_iUnion.mp hx with ⟨q, hq⟩
    exact doubleCoset_subset_transporter (Quotient.out q : transporter L H).2 hq

/-- Distinct classes in `Subgroup.transporterDoubleCosetQuotient L H` yield pairwise disjoint
$(N_G(H), N_G(L))$-double cosets in $G$. -/
theorem pairwise_disjoint_transporter_doubleCoset (L H : Subgroup G) :
    Pairwise (Function.onFun Disjoint fun q : transporterDoubleCosetQuotient L H ↦
      DoubleCoset.doubleCoset (Quotient.out q : transporter L H).1
        (normalizer (H : Set G)) (normalizer (L : Set G))) := by
  let _ := transporterRightInvMulAction L H
  let _ := transporterRightInvSMulCommClass L H
  intro q₁ q₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rcases DoubleCoset.mem_doubleCoset.mp hx₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases DoubleCoset.mem_doubleCoset.mp hx₂ with ⟨a₂, ha₂, b₂, hb₂, hEq⟩
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  refine Quotient.sound (MulAction.doubleOrbitRel_iff.mpr
    ⟨⟨a₂⁻¹ * a₁, mul_mem (inv_mem ha₂) ha₁⟩, ⟨b₂ * b₁⁻¹, mul_mem hb₂ (inv_mem hb₁)⟩,
      Subtype.ext ?_⟩)
  change (a₂⁻¹ * a₁) * ((Quotient.out q₁ : transporter L H).1 * (b₂ * b₁⁻¹)⁻¹) =
    (Quotient.out q₂ : transporter L H).1
  calc _ = a₂⁻¹ * (a₁ * (Quotient.out q₁ : transporter L H).1 * b₁) * b₂⁻¹ := by group
    _ = a₂⁻¹ * (a₂ * (Quotient.out q₂ : transporter L H).1 * b₂) * b₂⁻¹ := by rw [hEq]
    _ = _ := by group

/-- Finiteness of $N_G(H) \backslash N(L, H)$ implies finiteness of
$N_G(H) \backslash N(L, H) / N_G(L)$. -/
theorem finite_transporterDoubleCosetQuotient_of_finite (L H : Subgroup G)
    [Finite (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H))] :
    Finite (transporterDoubleCosetQuotient L H) := by
  let _ := transporterRightInvMulAction L H
  let _ := transporterRightInvSMulCommClass L H
  have _ : Finite (MulAction.orbitRel.Quotient (normalizer (L : Set G))
      (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H))) :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  exact Finite.of_equiv _ (MulAction.iteratedOrbitEquivDoubleOrbit
    (G := normalizer (H : Set G)) (H := normalizer (L : Set G)) (X := transporter L H))

/-- Positive subconjugate multiplicity $n(L, H) > 0$ implies finiteness of
$N_G(H) \backslash N(L, H)$. -/
theorem finite_transporterNormalizerQuotient_of_subconjugateCount_pos {L H : Subgroup G}
    (h : 0 < OrbitType.subconjugateCount (OrbitType.mk L) (OrbitType.mk H)) :
    Finite (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H)) :=
  (Nat.card_pos_iff.mp (card_transporterNormalizerQuotient_eq_subconjugateCount L H ▸ h)).2

/-- Whenever $N_G(H) \backslash N(L, H)$ is finite, $N(L, H)$ decomposes as a finite disjoint union
of $(N_G(H), N_G(L))$-double cosets. -/
theorem exists_finite_doubleCoset_partition_transporter (L H : Subgroup G)
    [Finite (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H))] :
    ∃ (n : ℕ) (g : Fin n → G),
      (∀ i, g i ∈ transporter L H) ∧
      Pairwise (Function.onFun Disjoint fun i ↦
        DoubleCoset.doubleCoset (g i) (normalizer (H : Set G)) (normalizer (L : Set G))) ∧
      transporter L H =
        ⋃ i : Fin n,
          DoubleCoset.doubleCoset (g i) (normalizer (H : Set G)) (normalizer (L : Set G)) := by
  have _ := finite_transporterDoubleCosetQuotient_of_finite L H
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (transporterDoubleCosetQuotient L H)
  refine ⟨n, fun i ↦ (Quotient.out (e.symm i) : transporter L H).1,
    fun i ↦ (Quotient.out (e.symm i) : transporter L H).2,
    fun i j hij ↦ pairwise_disjoint_transporter_doubleCoset L H (e.symm.injective.ne hij),
    (transporter_eq_iUnion_doubleCoset L H).trans
      (e.symm.surjective.iUnion_comp fun q : transporterDoubleCosetQuotient L H ↦
        DoubleCoset.doubleCoset (Quotient.out q : transporter L H).1
          (normalizer (H : Set G)) (normalizer (L : Set G))).symm⟩

/-- When $L \le H$ and $N_G(H) \backslash N(L, H)$ is finite, the finite disjoint
$(N_G(H), N_G(L))$-double-coset partition of $N(L, H)$ can be indexed with $g_0 = 1$. -/
theorem exists_finite_doubleCoset_partition_transporter_of_le {L H : Subgroup G} (hLH : L ≤ H)
    [Finite (MulAction.orbitRel.Quotient (normalizer (H : Set G)) (transporter L H))] :
    ∃ (n : ℕ) (g : Fin (n + 1) → G), g 0 = 1 ∧ (∀ i, g i ∈ transporter L H) ∧
      Pairwise (Function.onFun Disjoint fun i ↦
        DoubleCoset.doubleCoset (g i) (normalizer (H : Set G)) (normalizer (L : Set G))) ∧
      transporter L H = ⋃ i : Fin (n + 1),
        DoubleCoset.doubleCoset (g i) (normalizer (H : Set G)) (normalizer (L : Set G)) := by
  classical
  obtain ⟨m, g, hg_mem, hg_disj, hg_union⟩ := exists_finite_doubleCoset_partition_transporter L H
  rcases Set.mem_iUnion.mp (hg_union ▸ one_mem_transporter_iff.mpr hLH) with ⟨i₀, hi₀⟩
  cases m with
  | zero => exact Fin.elim0 i₀
  | succ n =>
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let g' : Fin (n + 1) → G := fun i ↦ if i = 0 then 1 else g (σ i)
    have hcoset : ∀ i : Fin (n + 1),
        DoubleCoset.doubleCoset (g' i) (normalizer (H : Set G)) (normalizer (L : Set G)) =
          DoubleCoset.doubleCoset (g (σ i)) (normalizer (H : Set G)) (normalizer (L : Set G)) := by
      intro i; by_cases hi : i = 0
      · subst hi; simpa [g', σ] using DoubleCoset.doubleCoset_eq_of_mem hi₀
      · simp [g', hi]
    refine ⟨n, g', by simp [g'], fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simpa [g'] using one_mem_transporter_iff.mpr hLH
        · simp [g', hi, hg_mem],
      fun i j hij ↦ by simp only [Function.onFun, hcoset]; exact hg_disj (σ.injective.ne hij), ?_⟩
    rw [hg_union, ← σ.surjective.iUnion_comp]; exact Set.iUnion_congr fun i ↦ (hcoset i).symm

end Subgroup

/-! ### Pullback actions along group homomorphisms and Burnside ring restriction -/

namespace MulAction

variable {G' G : Type*} [Group G'] [Group G]

/-- The stabilizer of $x \in X$ under `MulAction.compHom X ψ` is
$(\mathrm{Stab}_G(x)).\mathrm{comap}\,\psi$. -/
theorem stabilizer_compHom (ψ : G' →* G) {X : Type*} [MulAction G X] (x : X) :
    @stabilizer G' X _ (compHom X ψ) x = (stabilizer G x).comap ψ := rfl

/-- The stabilizer of $g H \in G / H$ under the pullback action along $\psi : G' \to^* G$ equals
$\psi^{-1}(g H g^{-1})$. -/
theorem stabilizer_compHom_quotient (ψ : G' →* G) (H : Subgroup G) (g : G) :
    @stabilizer G' (G ⧸ H) _ (compHom (G ⧸ H) ψ) (g : G ⧸ H) = (MulAut.conj g • H).comap ψ := by
  rw [stabilizer_compHom, stabilizer_quotient_mk]

/-- The $K$-fixed-point set of `MulAction.compHom X ψ` coincides with the $\psi(K)$-fixed-point
set of $X$. -/
theorem fixedPointsSet_compHom (ψ : G' →* G) (K : Subgroup G') (X : Type*) [MulAction G X] :
    @fixedPointsSet G' _ K X (compHom X ψ) = fixedPointsSet (K.map ψ) X := by
  ext x; change (∀ k ∈ K, ψ k • x = x) ↔ ∀ g ∈ K.map ψ, g • x = x; simp [Subgroup.mem_map]

end MulAction

namespace OrbitType

variable {G' G G'' : Type*} [Group G'] [Group G] [Group G'']

private lemma map_conj_smul (ψ : G' →* G) (g' : G') (K : Subgroup G') :
    (MulAut.conj g' • K).map ψ = MulAut.conj (ψ g') • K.map ψ := by
  ext y; simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨(MulAut.conj g')⁻¹ • x, hx, by subst h; simp⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  refine ⟨MulAut.conj g' • x, by simpa [MulAut.conj_apply, mul_assoc] using hx, ?_⟩
  have hxy' : ψ x = (ψ g')⁻¹ * y * ψ g' := by simpa [MulAut.conj_apply] using hxy
  simp [MulAut.conj_apply, hxy', mul_assoc]

/-- Pushforward of orbit types $\Phi(G') \to \Phi(G)$ sending $(K) \mapsto (\psi(K))$. -/
def map (ψ : G' →* G) : OrbitType G' → OrbitType G :=
  Quotient.lift (s := Subgroup.conjSetoid G') (fun K : Subgroup G' ↦ OrbitType.mk (K.map ψ))
    fun K₁ _ h ↦ by
      rcases Subgroup.isConjugate_iff.mp h with ⟨g', rfl⟩
      exact OrbitType.mk_eq_mk_iff.mpr ⟨ψ g', (map_conj_smul ψ g' K₁).symm⟩

@[simp, grind =] lemma map_mk (ψ : G' →* G) (K : Subgroup G') :
    map ψ (OrbitType.mk K) = OrbitType.mk (K.map ψ) := rfl

@[simp] lemma map_id (o : OrbitType G) : map (MonoidHom.id G) o = o :=
  OrbitType.ind (fun K ↦ by simp [Subgroup.map_id]) o

lemma map_comp (φ : G →* G'') (ψ : G' →* G) (o : OrbitType G') :
    map (φ.comp ψ) o = map φ (map ψ o) :=
  OrbitType.ind (fun K ↦ by simp [Subgroup.map_map]) o

/-- `OrbitType.map ψ` is monotone with respect to the subconjugacy preorder. -/
lemma map_mono (ψ : G' →* G) : Monotone (map ψ) := by
  intro o₁ o₂ h
  induction o₁ using OrbitType.ind with | h K₁ =>
  induction o₂ using OrbitType.ind with | h K₂ =>
  rcases mk_le_mk_iff.mp h with ⟨g', hg'⟩
  exact mk_le_mk_iff.mpr ⟨ψ g', (map_conj_smul ψ g' K₁).symm ▸ Subgroup.map_mono hg'⟩

end OrbitType

namespace BurnsideRing

section Restriction

variable {G' G G'' : Type*} [Group G'] [Group G] [Group G'']

private lemma mark_ofMulAction_compHom [Finite G] [Finite G'] (ψ : G' →* G)
    (X : Type*) [MulAction G X] [Finite X] (K : Subgroup G') :
    mark (OrbitType.mk K) (@ofMulAction G' _ _ X (MulAction.compHom X ψ)) =
      mark (OrbitType.mk (K.map ψ)) (ofMulAction X) := by
  let _ := MulAction.compHom X ψ
  rw [mark_ofMulAction, mark_ofMulAction, MulAction.fixedPointsSet_compHom]

private lemma mark_sum_restrict [Finite G] [Finite G'] (ψ : G' →* G)
    (K : Subgroup G') (x : BurnsideRing G) :
    mark (OrbitType.mk K)
        (∑ o : OrbitType G,
          x.coeff o • @ofMulAction G' _ _ (G ⧸ o.out) (MulAction.compHom (G ⧸ o.out) ψ)) =
      mark (OrbitType.mk (K.map ψ)) x := by
  conv_rhs => rw [← sum_coeff_smul_basis x]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun o _ ↦ by
    rw [mark_zsmul, mark_zsmul, mark_ofMulAction_compHom, ofMulAction_quotient, OrbitType.mk_out]

/-- The Burnside ring restriction homomorphism $\Psi : A(G) \to A(G')$ induced by a homomorphism
$\psi : G' \to^* G$ of finite groups, extending $(H) \mapsto [G/H]$ under `MulAction.compHom`. -/
noncomputable def restrictHom [Finite G] [Finite G'] (ψ : G' →* G) :
    BurnsideRing G →+* BurnsideRing G' where
  toFun x := ∑ o : OrbitType G,
    x.coeff o • @ofMulAction G' _ _ (G ⧸ o.out) (MulAction.compHom (G ⧸ o.out) ψ)
  map_one' := mark_injective fun oK ↦ OrbitType.ind (fun _ ↦ by
    rw [mark_sum_restrict, mark_one, mark_one]) oK
  map_mul' _ _ := mark_injective fun oK ↦ OrbitType.ind (fun _ ↦ by
    rw [mark_sum_restrict, mark_mul, mark_mul, mark_sum_restrict, mark_sum_restrict]) oK
  map_zero' := mark_injective fun oK ↦ OrbitType.ind (fun _ ↦ by
    rw [mark_sum_restrict, map_zero, map_zero]) oK
  map_add' _ _ := mark_injective fun oK ↦ OrbitType.ind (fun _ ↦ by
    rw [mark_sum_restrict, map_add, map_add, mark_sum_restrict, mark_sum_restrict]) oK

/-- Evaluation formula for `BurnsideRing.restrictHom ψ`. -/
lemma restrictHom_def [Finite G] [Finite G'] (ψ : G' →* G) (x : BurnsideRing G) :
    restrictHom ψ x = ∑ o : OrbitType G,
      x.coeff o • @ofMulAction G' _ _ (G ⧸ o.out) (MulAction.compHom (G ⧸ o.out) ψ) := rfl

/-- Mark formula for Burnside restriction: $\Phi_K(\Psi(x)) = \Phi_{\psi(K)}(x)$. -/
theorem mark_restrictHom [Finite G] [Finite G'] (ψ : G' →* G) (K : Subgroup G')
    (x : BurnsideRing G) :
    mark (OrbitType.mk K) (restrictHom ψ x) = mark (OrbitType.mk (K.map ψ)) x :=
  mark_sum_restrict ψ K x

@[simp] theorem mark_restrictHom_orbitType [Finite G] [Finite G'] (ψ : G' →* G) (oK : OrbitType G')
    (x : BurnsideRing G) : mark oK (restrictHom ψ x) = mark (OrbitType.map ψ oK) x :=
  OrbitType.ind (fun K ↦ mark_restrictHom ψ K x) oK

/-- `BurnsideRing.restrictHom ψ` coincides with reconstruction via `BurnsideRing.ofMarks`. -/
theorem restrictHom_eq_ofMarks [Finite G] [Finite G'] (ψ : G' →* G) (x : BurnsideRing G) :
    restrictHom ψ x = ofMarks (fun oK ↦ mark (OrbitType.map ψ oK) x) := by
  have hfun : (fun oK : OrbitType G' ↦ mark (OrbitType.map ψ oK) x) =
      fun oK ↦ mark oK (restrictHom ψ x) := funext fun oK ↦ (mark_restrictHom_orbitType ψ oK x).symm
  rw [hfun, ofMarks_mark]

/-- Restricting $[X]$ yields the Burnside class of $X$ under `MulAction.compHom X ψ`. -/
theorem restrictHom_ofMulAction [Finite G] [Finite G'] (ψ : G' →* G)
    (X : Type*) [MulAction G X] [Finite X] :
    restrictHom ψ (ofMulAction X) = @ofMulAction G' _ _ X (MulAction.compHom X ψ) :=
  mark_injective fun oK ↦ OrbitType.ind (fun _ ↦ by
    rw [mark_restrictHom, mark_ofMulAction_compHom]) oK

/-- Restricting a basis generator $(H) \in A(G)$ yields $[G / H]$ under the pulled-back action. -/
theorem restrictHom_basis [Finite G] [Finite G'] (ψ : G' →* G) (H : Subgroup G) :
    restrictHom ψ (basis (OrbitType.mk H)) =
      @ofMulAction G' _ _ (G ⧸ H) (MulAction.compHom (G ⧸ H) ψ) := by
  rw [← ofMulAction_quotient H, restrictHom_ofMulAction]

/-- Restriction along the identity homomorphism is the identity on $A(G)$. -/
@[simp] theorem restrictHom_id [Finite G] :
    restrictHom (MonoidHom.id G) = RingHom.id (BurnsideRing G) :=
  RingHom.ext fun _ ↦ mark_injective fun _ ↦ by simp

/-- Contravariant functoriality of Burnside restriction. -/
theorem restrictHom_comp [Finite G] [Finite G'] [Finite G''] (φ : G →* G'') (ψ : G' →* G) :
    restrictHom (φ.comp ψ) = (restrictHom ψ).comp (restrictHom φ) :=
  RingHom.ext fun _ ↦ mark_injective fun _ ↦ by simp [OrbitType.map_comp]

/-- Orbit-stratum coefficient formula: $\mathrm{coeff}_K(\Psi(H)) = |(G/H)_{(K)} / G'|$. -/
theorem coeff_restrictHom_basis [Finite G] [Finite G'] (ψ : G' →* G)
    (H : Subgroup G) (K : Subgroup G') :
    (restrictHom ψ (basis (OrbitType.mk H))).coeff (OrbitType.mk K) =
      (Nat.card (@MulAction.orbitRel.Quotient G'
        (@MulAction.orbitTypeSet G' _ K (G ⧸ H) (MulAction.compHom (G ⧸ H) ψ)) _
        (@MulAction.instMulActionOrbitTypeSet G' _ K (G ⧸ H)
          (MulAction.compHom (G ⧸ H) ψ))) : ℤ) := by
  let _ := MulAction.compHom (G ⧸ H) ψ
  rw [restrictHom_basis, coeff_ofMulAction, MulAction.card_orbitTypeQuotient_eq_orbitCount]

/-- Exact-isotropy coefficient formula: $\mathrm{coeff}_K(\Psi(H)) = |(G/H)_K / N_{G'}(K)|$. -/
theorem coeff_restrictHom_basis_eq_exactIsotropy [Finite G] [Finite G'] (ψ : G' →* G)
    (H : Subgroup G) (K : Subgroup G') :
    (restrictHom ψ (basis (OrbitType.mk H))).coeff (OrbitType.mk K) =
      (Nat.card (@MulAction.orbitRel.Quotient (Subgroup.normalizer (K : Set G'))
        (@MulAction.exactIsotropySet G' _ K (G ⧸ H) (MulAction.compHom (G ⧸ H) ψ)) _
        (@MulAction.instMulActionNormalizerExactIsotropySet G' _ K (G ⧸ H)
          (MulAction.compHom (G ⧸ H) ψ))) : ℤ) := by
  let _ := MulAction.compHom (G ⧸ H) ψ
  rw [restrictHom_basis, coeff_ofMulAction, MulAction.card_exactIsotropyQuotient_eq_orbitCount]

/-- Basis expansion of `BurnsideRing.restrictHom ψ (basis (OrbitType.mk H))` over $\Phi(G')$. -/
theorem restrictHom_basis_eq_sum [Finite G] [Finite G'] (ψ : G' →* G) (H : Subgroup G) :
    restrictHom ψ (basis (OrbitType.mk H)) =
      ∑ oK : OrbitType G',
        (@MulAction.orbitCount G' _ (G ⧸ H) (MulAction.compHom (G ⧸ H) ψ) oK : ℤ) • basis oK := by
  let _ := MulAction.compHom (G ⧸ H) ψ
  rw [← sum_coeff_smul_basis (restrictHom ψ (basis (OrbitType.mk H)))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [restrictHom_basis, coeff_ofMulAction]

end Restriction

/-! ### Non-vacuity witnesses on `Equiv.Perm (Fin 3)` -/

section Witnesses

private lemma mem_zpowers_swap_iff (a b : Fin 3) (x : Equiv.Perm (Fin 3)) :
    x ∈ Subgroup.zpowers (Equiv.swap a b) ↔ x = 1 ∨ x = Equiv.swap a b := by
  refine ⟨fun hx ↦ ?_,
    fun hx ↦ hx.elim (fun h ↦ h ▸ one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)⟩
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul, zpow_one]

private lemma card_zpowers_swap01_perm_fin3 :
    Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
  rw [Nat.card_zpowers,
    orderOf_eq_prime (p := 2) (by decide : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1) (by decide)]

private lemma card_perm_fin3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

private lemma card_quotient_swap01_perm_fin3 :
    Nat.card (Equiv.Perm (Fin 3) ⧸ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 3 := by
  have hmul := Subgroup.card_mul_index (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
  rw [Subgroup.index_eq_card, card_zpowers_swap01_perm_fin3, card_perm_fin3] at hmul; omega

/-- Concrete transporter and subconjugate-count witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$:
for $H_1 = \langle (0\ 1) \rangle$ and $H_2 = \langle (0\ 2) \rangle$, $(1\ 2) \in N(H_1, H_2)$,
$1 \notin N(H_1, H_2)$, $N(H_1, H_1) = N_{S_3}(H_1)$, and
$|N_{S_3}(H_1) \backslash N(\bot, H_1)| = n(\bot, H_1) = 3$. -/
theorem transporter_and_subconjugateCount_perm_fin3 :
    let H₁ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let H₂ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
    Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.transporter H₁ H₂ ∧
      (1 : Equiv.Perm (Fin 3)) ∉ Subgroup.transporter H₁ H₂ ∧
      Subgroup.transporter H₁ H₁ =
        (Subgroup.normalizer (H₁ : Set (Equiv.Perm (Fin 3))) : Set _) ∧
      Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.normalizer (H₁ : Set (Equiv.Perm (Fin 3))))
          (Subgroup.transporter ⊥ H₁)) = 3 ∧
      OrbitType.subconjugateCount (OrbitType.mk (⊥ : Subgroup (Equiv.Perm (Fin 3))))
        (OrbitType.mk H₁) = 3 := by
  intro H₁ H₂
  have hnorm_eq : Subgroup.normalizer (H₁ : Set (Equiv.Perm (Fin 3))) = H₁ :=
    le_antisymm (fun g hg ↦ (mem_zpowers_swap_iff 0 1 g).mpr <|
      (by decide : ∀ x : Equiv.Perm (Fin 3),
        (x * Equiv.swap 0 1 * x⁻¹ = 1 ∨ x * Equiv.swap 0 1 * x⁻¹ = Equiv.swap 0 1) →
          x = 1 ∨ x = Equiv.swap 0 1) g
        ((mem_zpowers_swap_iff 0 1 _).mp
          ((Subgroup.mem_normalizer_iff.mp hg _).mp (Subgroup.mem_zpowers _))))
      Subgroup.le_normalizer
  have hcount : OrbitType.subconjugateCount (OrbitType.mk (⊥ : Subgroup (Equiv.Perm (Fin 3))))
      (OrbitType.mk H₁) = 3 := by
    have _ : Unique H₁.WeylGroup := ⟨⟨1⟩, fun w ↦ by
      obtain ⟨n, rfl⟩ := H₁.normalizerQuotientMk_surjective w
      exact (H₁.normalizerQuotientMk_eq_one_iff n).mpr ((SetLike.ext_iff.mp hnorm_eq _).mp n.2)⟩
    have hfix := MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) H₁
    rw [show MulAction.fixedPointsSet (⊥ : Subgroup (Equiv.Perm (Fin 3)))
        (Equiv.Perm (Fin 3) ⧸ H₁) = Set.univ from by ext; simp,
      Nat.card_congr (Equiv.Set.univ _), card_quotient_swap01_perm_fin3,
      show (OrbitType.mk H₁).weylCard = 1 from Nat.card_unique, mul_one] at hfix
    exact hfix.symm
  refine ⟨?_, ?_, Subgroup.transporter_self_eq_normalizer H₁,
    (Subgroup.card_transporterNormalizerQuotient_eq_subconjugateCount ⊥ H₁).trans hcount, hcount⟩
  · rw [Subgroup.mem_transporter_iff_forall]; intro l hl
    rw [mem_zpowers_swap_iff] at hl ⊢; rcases hl with rfl | rfl <;> decide
  · rw [Subgroup.one_mem_transporter_iff]; intro hle
    exact (by decide : ¬ (Equiv.swap (0 : Fin 3) 1 = 1 ∨ Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2))
      ((mem_zpowers_swap_iff 0 2 _).mp (hle (Subgroup.mem_zpowers _)))

/-- Concrete Burnside restriction witness along $\iota : A_3 \hookrightarrow S_3$:
restricting $(A_3)$ yields $2 \cdot 1_{A(A_3)}$, while restricting $(\langle (0\ 1) \rangle)$
yields $(\bot) \in A(A_3)$. -/
theorem restrictHom_alternatingGroup_perm_fin3 :
    let ι : alternatingGroup (Fin 3) →* Equiv.Perm (Fin 3) := (alternatingGroup (Fin 3)).subtype
    let H₁ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    restrictHom ι (basis (OrbitType.mk (alternatingGroup (Fin 3)))) =
        (2 : ℤ) • (1 : BurnsideRing (alternatingGroup (Fin 3))) ∧
      restrictHom ι (basis (OrbitType.mk H₁)) =
        basis (⊥ : OrbitType (alternatingGroup (Fin 3))) := by
  intro ι H₁
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  constructor
  · refine mark_injective fun oK ↦ OrbitType.ind (fun K ↦ ?_) oK
    rw [mark_restrictHom, mark_zsmul, mark_one, mul_one, ← ofMulAction_quotient, mark_ofMulAction]
    have hfix : MulAction.fixedPointsSet (K.map ι)
        (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = Set.univ := by
      ext q; induction q using QuotientGroup.induction_on with | H g =>
      simp only [MulAction.mem_fixedPointsSet_iff, Set.mem_univ, iff_true, Subgroup.mem_map]
      rintro _ ⟨k, _, rfl⟩; rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      have hinv : (ι k)⁻¹ ∈ alternatingGroup (Fin 3) := inv_mem k.2
      simpa [mul_assoc] using
        Subgroup.Normal.conj_mem' (H := alternatingGroup (Fin 3)) inferInstance _ hinv g
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 3))
    rw [Subgroup.index_eq_card, hcardA3, card_perm_fin3] at hmul
    rw [hfix, Nat.card_congr (Equiv.Set.univ _)]; omega
  · refine mark_injective fun oK ↦ OrbitType.ind (fun K ↦ ?_) oK
    rw [mark_restrictHom, ← ofMulAction_quotient, mark_ofMulAction]
    rcases (Nat.dvd_prime Nat.prime_three).mp
      (hcardA3 ▸ Subgroup.card_subgroup_dvd_card K) with h1 | h3
    · have hbot : Nat.card (⊥ : Subgroup (alternatingGroup (Fin 3))) = 1 := Nat.card_unique
      have hK : K = ⊥ := (Subgroup.eq_of_le_of_card_ge bot_le (by omega)).symm
      subst hK
      rw [Subgroup.map_bot, ← OrbitType.bot_def, mark_basis, OrbitType.subconjugateCount_self,
        OrbitType.weylCard_bot, hcardA3,
        show MulAction.fixedPointsSet (⊥ : Subgroup (Equiv.Perm (Fin 3)))
          (Equiv.Perm (Fin 3) ⧸ H₁) = Set.univ from by ext; simp,
        Nat.card_congr (Equiv.Set.univ _), card_quotient_swap01_perm_fin3]; norm_num
    · have hK : K = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
        (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardA3]; omega)
      subst hK
      have _ : Nontrivial (alternatingGroup (Fin 3)) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rw [← OrbitType.top_def, mark_basis,
        OrbitType.subconjugateCount_eq_zero_of_not_le (not_le_of_gt bot_lt_top),
        Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ by
          have hcm : Nat.card ↥((⊤ : Subgroup (alternatingGroup (Fin 3))).map ι) = 3 :=
            (Nat.card_congr ((Subgroup.equivMapOfInjective
              (⊤ : Subgroup (alternatingGroup (Fin 3))) ι Subtype.val_injective).symm.toEquiv.trans
              Subgroup.topEquiv.toEquiv)).trans hcardA3
          have hcs : Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 3)) q) = 2 := by
            rw [(OrbitType.mk_eq_mk_iff.mp (MulAction.orbitType_stabilizer_quotient H₁ q)).card_eq]
            exact card_zpowers_swap01_perm_fin3
          have := Subgroup.card_le_of_le (MulAction.mem_fixedPointsSet_iff_le_stabilizer.mp hq)
          omega⟩)]; simp

end Witnesses

end BurnsideRing
