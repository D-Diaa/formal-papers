module

public import PaperLib.NumberTheory.AbelianVariety.SerreTate.BilinearTorusCoord

/-!
# Cartier Duality, Morphism Lifting, Canonical Liftings, and Principal Polarizations

This module develops the functorial and structural properties of Serre–Tate $q$-coordinates for
ordinary Barsotti–Tate groups over a field $k$ of characteristic $p$:

* **Cartier duality transpose**: swapping the étale and dual-étale Tate modules induces a
  canonical $\mathbb{Z}_p$-linear involution `dualDeformation` on $\mathrm{Def}(G_0)(A)$ whose
  Serre–Tate pairing is the transpose $q_{G^\vee/A}(y, x) = q_{G/A}(x, y)$
  (`qPairing_dualDeformation`).
* **Morphism and endomorphism lifting criterion (Katz)**: a morphism `f : OrdinaryBTHom G₀ H₀`
  between ordinary Barsotti–Tate groups over $k$ lifts to a morphism of connected–étale
  extensions `ExtHomLift f E_G E_H` over $A \in \mathcal{C}_\Lambda$ if and only if
  $q_{E_H/A}(f^{\mathrm{\acute{e}t}}(x), y) = q_{E_G/A}(x, (f^\vee)^{\mathrm{\acute{e}t}}(y))$
  for all $x \in T_p(G_0^{\mathrm{\acute{e}t}})$ and
  $y \in T_p((H_0^\vee)^{\mathrm{\acute{e}t}})$ (`nonempty_extHomLift_iff_qPairing_eq`), and any
  such lift is unique (`extHomLift_unique`).
* **Canonical lifting**: the split deformation `canonicalLift G₀ A` is uniquely characterized by
  four equivalent conditions (`canonicalLift_tfae`): trivial Serre–Tate pairing
  $q_{G/A} \equiv 1$, lifting of every endomorphism of $G_0$, and lifting of the Frobenius
  endomorphism (`existsUnique_canonicalLift_of_frobenius`).
* **Principal polarizations and the symmetric formal subtorus**: a principal polarization
  $\lambda_0 : G_0 \xrightarrow{\sim} G_0^\vee$ lifts to a deformation $G$ if and only if the
  paired Serre–Tate matrix $q_{G/A}(x, \lambda_0(y))$ is symmetric
  (`isPolarizedDeformation_iff_qPairing_symm`). The resulting polarized deformation functor
  $\mathrm{Def}(G_0, \lambda_0)$ is pro-represented by the $g(g+1)/2$-dimensional symmetric formal
  subtorus (`polarizedProRepNatIso`), satisfies Schlessinger's conditions `(H₀)`–`(H₄)`, and has
  tangent space of $k$-dimension $g(g+1)/2$ (`finrank_tangentSpace_polarizedDeformationFunctor`).
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation
open scoped TensorProduct

namespace PaperLib.SerreTate

universe u v w

/-! ### Cartier Duality and Transpose of the Serre–Tate Pairing -/

section CartierDuality

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- Cartier dual of a deformation class $G \in \mathrm{Def}(G_0)(A)$, defined by transposing the
Serre–Tate extension homomorphism $T_p(G_0^{\mathrm{\acute{e}t}}) \to
\mathrm{Hom}(T_p((G_0^\vee)^{\mathrm{\acute{e}t}}), \widehat{\mathbb{G}}_m(A))$. -/
noncomputable def dualDeformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) : DeformationClass G₀.dual A :=
  DeformationClass.ofExtensionHom (DeformationClass.toExtensionHom G).flip

/-- **Cartier Duality Transpose Law**: the Serre–Tate pairing of the dual deformation is the
transpose of the original pairing, $q_{G^\vee/A}(y, x) = q_{G/A}(x, y)$. -/
@[simp, grind =]
theorem qPairing_dualDeformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (y : G₀.dual.EtaleTate) (x : G₀.dual.DualEtaleTate) :
    qPairing (dualDeformation G) y x = qPairing G x y := by
  let φ : G₀.dual.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀.dual A :=
    (DeformationClass.toExtensionHom G).flip
  have h1 : qPairing (dualDeformation G) y x = (φ y x).toFormalGm :=
    qPairing_ofExtensionHom φ y x
  have h2 : qPairing G x y = (DeformationClass.toExtensionHom G x y).toFormalGm := by
    conv_lhs => rw [← DeformationClass.ofExtensionHom_toExtensionHom G]
    exact qPairing_ofExtensionHom _ x y
  exact h1.trans h2.symm

@[simp, grind =]
theorem dualDeformation_dualDeformation {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) :
    dualDeformation (dualDeformation G) = G := by
  apply DeformationClass.ext
  let φ : G₀.dual.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀.dual A :=
    (DeformationClass.toExtensionHom G).flip
  let ψ : G₀.dual.dual.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀.dual.dual A :=
    (DeformationClass.toExtensionHom (dualDeformation G)).flip
  have h1 : DeformationClass.toExtensionHom (dualDeformation (dualDeformation G)) = ψ :=
    DeformationClass.toExtensionHom_ofExtensionHom ψ
  have h2 : DeformationClass.toExtensionHom (dualDeformation G) = φ :=
    DeformationClass.toExtensionHom_ofExtensionHom φ
  rw [h1]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  change DeformationClass.toExtensionHom (dualDeformation G) y x =
    DeformationClass.toExtensionHom G x y
  rw [h2]
  rfl

@[simp, grind =]
theorem dualDeformation_zero (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    dualDeformation (0 : DeformationClass G₀ A) = 0 := by
  apply deformationClass_ext_qPairing
  intro y x
  let x' : G₀.EtaleTate := x
  let y' : G₀.DualEtaleTate := y
  exact (qPairing_dualDeformation (0 : DeformationClass G₀ A) y x).trans
    ((qPairing_zero_deformation x' y').trans (qPairing_zero_deformation y x).symm)

@[simp, grind =]
theorem dualDeformation_add {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G₁ G₂ : DeformationClass G₀ A) :
    dualDeformation (G₁ + G₂) = dualDeformation G₁ + dualDeformation G₂ := by
  apply deformationClass_ext_qPairing
  intro y x
  let x' : G₀.EtaleTate := x
  let y' : G₀.DualEtaleTate := y
  calc qPairing (dualDeformation (G₁ + G₂)) y x
      = qPairing (G₁ + G₂) x' y' := qPairing_dualDeformation (G₁ + G₂) y x
    _ = qPairing G₁ x' y' * qPairing G₂ x' y' := qPairing_add_deformation G₁ G₂ x' y'
    _ = qPairing (dualDeformation G₁) y x * qPairing (dualDeformation G₂) y x := by
          rw [qPairing_dualDeformation, qPairing_dualDeformation]
    _ = qPairing (dualDeformation G₁ + dualDeformation G₂) y x :=
          (qPairing_add_deformation (dualDeformation G₁) (dualDeformation G₂) y x).symm

@[simp, grind =]
theorem dualDeformation_smul {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (a : ℤ_[p]) (G : DeformationClass G₀ A) :
    dualDeformation (a • G) = a • dualDeformation G := by
  apply DeformationClass.ext
  let φ₁ : G₀.dual.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀.dual A :=
    (DeformationClass.toExtensionHom (a • G)).flip
  let φ₂ : G₀.dual.EtaleTate →ₗ[ℤ_[p]] MultGroup G₀.dual A :=
    (DeformationClass.toExtensionHom G).flip
  have h1 : DeformationClass.toExtensionHom (dualDeformation (a • G)) = φ₁ :=
    DeformationClass.toExtensionHom_ofExtensionHom φ₁
  have h2 : DeformationClass.toExtensionHom (dualDeformation G) = φ₂ :=
    DeformationClass.toExtensionHom_ofExtensionHom φ₂
  rw [DeformationClass.toExtensionHom_smul, h1, h2]
  refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
  change DeformationClass.toExtensionHom (a • G) x y =
    a • DeformationClass.toExtensionHom G x y
  rw [DeformationClass.toExtensionHom_smul]
  rfl

@[simp, grind =]
theorem dualDeformation_map {G₀ : OrdinaryBTGroup.{u} p} {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (G : DeformationClass G₀ A) :
    dualDeformation (DeformationClass.map f G) = DeformationClass.map f (dualDeformation G) := by
  apply deformationClass_ext_qPairing
  intro y x
  let x' : G₀.EtaleTate := x
  let y' : G₀.DualEtaleTate := y
  calc qPairing (dualDeformation (DeformationClass.map f G)) y x
      = qPairing (DeformationClass.map f G) x' y' :=
          qPairing_dualDeformation (DeformationClass.map f G) y x
    _ = FormalGm.map f (qPairing G x' y') := qPairing_map f G x' y'
    _ = FormalGm.map f (qPairing (dualDeformation G) y x) := by
          rw [qPairing_dualDeformation]
    _ = qPairing (DeformationClass.map f (dualDeformation G)) y x :=
          (qPairing_map f (dualDeformation G) y x).symm

/-- $\mathbb{Z}_p$-linear Cartier duality isomorphism
$\mathrm{Def}(G_0)(A) \simeq \mathrm{Def}(G_0^\vee)(A)$. -/
noncomputable def dualDeformationEquiv (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    DeformationClass G₀ A ≃ₗ[ℤ_[p]] DeformationClass G₀.dual A where
  toFun := dualDeformation
  map_add' := dualDeformation_add
  map_smul' := dualDeformation_smul
  invFun := dualDeformation
  left_inv := dualDeformation_dualDeformation
  right_inv := dualDeformation_dualDeformation

variable (Λ k) in
/-- Natural isomorphism of deformation functors $\mathrm{Def}(G_0) \cong \mathrm{Def}(G_0^\vee)$
induced by Cartier duality. -/
noncomputable def dualDeformationNatIso (G₀ : OrdinaryBTGroup.{u} p) :
    deformationFunctor Λ k G₀ ≅ deformationFunctor Λ k G₀.dual :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (dualDeformationEquiv G₀ A).toEquiv)
    (fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun G ↦ by
      let G' : DeformationClass G₀ A := G
      exact dualDeformation_map f G')

end CartierDuality

/-! ### Morphisms of Ordinary Barsotti–Tate Groups and Katz's Lifting Criterion -/

section MorphismLifting

variable {p : ℕ} [Fact p.Prime]

/-- A morphism $f : G_0 \to H_0$ of ordinary Barsotti–Tate groups over $k$, given by the induced
$\mathbb{Z}_p$-linear maps on the étale Tate module $f^{\mathrm{\acute{e}t}} :
T_p(G_0^{\mathrm{\acute{e}t}}) \to T_p(H_0^{\mathrm{\acute{e}t}})$ and contravariantly on the
dual étale Tate module $(f^\vee)^{\mathrm{\acute{e}t}} : T_p((H_0^\vee)^{\mathrm{\acute{e}t}})
\to T_p((G_0^\vee)^{\mathrm{\acute{e}t}})$. -/
@[ext]
structure OrdinaryBTHom (G₀ H₀ : OrdinaryBTGroup.{u} p) : Type u where
  /-- Induced $\mathbb{Z}_p$-linear map on étale Tate modules. -/
  etaleMap : G₀.EtaleTate →ₗ[ℤ_[p]] H₀.EtaleTate
  /-- Contravariant $\mathbb{Z}_p$-linear map on dual étale Tate modules. -/
  dualMap : H₀.DualEtaleTate →ₗ[ℤ_[p]] G₀.DualEtaleTate

namespace OrdinaryBTHom

/-- Identity morphism on an ordinary Barsotti–Tate group. -/
noncomputable def id (G₀ : OrdinaryBTGroup.{u} p) : OrdinaryBTHom G₀ G₀ where
  etaleMap := LinearMap.id
  dualMap := LinearMap.id

/-- Composition of morphisms of ordinary Barsotti–Tate groups. -/
noncomputable def comp {G₀ H₀ K₀ : OrdinaryBTGroup.{u} p} (g : OrdinaryBTHom H₀ K₀)
    (f : OrdinaryBTHom G₀ H₀) : OrdinaryBTHom G₀ K₀ where
  etaleMap := g.etaleMap.comp f.etaleMap
  dualMap := f.dualMap.comp g.dualMap

/-- Cartier dual morphism $f^\vee : H_0^\vee \to G_0^\vee$. -/
def dual {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀) :
    OrdinaryBTHom H₀.dual G₀.dual where
  etaleMap := f.dualMap
  dualMap := f.etaleMap

/-- The Frobenius endomorphism on an ordinary Barsotti–Tate group over $k$: identity on the
étale Tate module (after identifying the Frobenius twist) and multiplication by $p$ on the
connected (multiplicative) dual étale Tate module. -/
noncomputable def frobeniusEndo (G₀ : OrdinaryBTGroup.{u} p) : OrdinaryBTHom G₀ G₀ where
  etaleMap := LinearMap.id
  dualMap := (p : ℤ_[p]) • LinearMap.id

@[simp, grind =]
theorem id_etaleMap (G₀ : OrdinaryBTGroup.{u} p) : (id G₀).etaleMap = LinearMap.id := by rfl

@[simp, grind =]
theorem id_dualMap (G₀ : OrdinaryBTGroup.{u} p) : (id G₀).dualMap = LinearMap.id := by rfl

@[simp, grind =]
theorem frobeniusEndo_etaleMap (G₀ : OrdinaryBTGroup.{u} p) :
    (frobeniusEndo G₀).etaleMap = LinearMap.id := by rfl

@[simp, grind =]
theorem frobeniusEndo_dualMap (G₀ : OrdinaryBTGroup.{u} p) :
    (frobeniusEndo G₀).dualMap = (p : ℤ_[p]) • LinearMap.id := by rfl

/-- Induced map on the rational étale Tate space $\mathbb{Q}_p \otimes_{\mathbb{Z}_p}
T_p(G_0^{\mathrm{\acute{e}t}})$. -/
noncomputable def onEtaleRational {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀) :
    EtaleRational G₀ →ₗ[ℤ_[p]] EtaleRational H₀ :=
  TensorProduct.map LinearMap.id f.etaleMap

@[simp, grind =]
theorem onEtaleRational_tmul {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀)
    (q : ℚ_[p]) (x : G₀.EtaleTate) :
    f.onEtaleRational (q ⊗ₜ[ℤ_[p]] x) = q ⊗ₜ[ℤ_[p]] f.etaleMap x := by rfl

@[grind =]
theorem onEtaleRational_etaleLatticeMap {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀)
    (x : G₀.EtaleTate) :
    f.onEtaleRational (etaleLatticeMap G₀ x) = etaleLatticeMap H₀ (f.etaleMap x) := by
  rw [etaleLatticeMap_apply, etaleLatticeMap_apply, onEtaleRational_tmul]

/-- Induced map on the étale $p$-divisible group $(\mathbb{Q}_p/\mathbb{Z}_p) \otimes_{\mathbb{Z}_p}
T_p(G_0^{\mathrm{\acute{e}t}})$. -/
noncomputable def onEtaleGroup {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀) :
    EtaleGroup G₀ →ₗ[ℤ_[p]] EtaleGroup H₀ :=
  let eQuot := LinearMap.quotKerEquivOfSurjective (etaleQuotMap G₀) (etaleQuotMap_surjective G₀)
  (Submodule.liftQ (LinearMap.ker (etaleQuotMap G₀))
    ((etaleQuotMap H₀).comp f.onEtaleRational) <| by
      intro v hv
      rw [ker_etaleQuotMap] at hv
      rcases hv with ⟨x, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, onEtaleRational_etaleLatticeMap,
        etaleQuotMap_etaleLatticeMap]).comp eQuot.symm.toLinearMap

@[simp, grind =]
theorem onEtaleGroup_etaleQuotMap {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀)
    (v : EtaleRational G₀) :
    f.onEtaleGroup (etaleQuotMap G₀ v) = etaleQuotMap H₀ (f.onEtaleRational v) := by
  unfold onEtaleGroup
  dsimp only
  rw [LinearMap.comp_apply]
  let eQuot := LinearMap.quotKerEquivOfSurjective (etaleQuotMap G₀) (etaleQuotMap_surjective G₀)
  have hmk : eQuot (Submodule.Quotient.mk v) = etaleQuotMap G₀ v := rfl
  rw [← hmk]
  change Submodule.liftQ _ _ _ (eQuot.symm (eQuot (Submodule.Quotient.mk v))) = _
  rw [eQuot.symm_apply_apply]
  rfl

variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- Induced map on multiplicative groups $\mathrm{Hom}(T_p((G_0^\vee)^{\mathrm{\acute{e}t}}),
\widehat{\mathbb{G}}_m(A)) \to \mathrm{Hom}(T_p((H_0^\vee)^{\mathrm{\acute{e}t}}),
\widehat{\mathbb{G}}_m(A))$ given by precomposition with `f.dualMap`. -/
noncomputable def onMultGroup {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀)
    (A : ArtinLocalAlg Λ k) : MultGroup G₀ A →ₗ[ℤ_[p]] MultGroup H₀ A where
  toFun m := m.comp f.dualMap
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem onMultGroup_apply {G₀ H₀ : OrdinaryBTGroup.{u} p} (f : OrdinaryBTHom G₀ H₀)
    (A : ArtinLocalAlg Λ k) (m : MultGroup G₀ A) (y : H₀.DualEtaleTate) :
    f.onMultGroup A m y = m (f.dualMap y) := by rfl

end OrdinaryBTHom

variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- A lift of a morphism $f : G_0 \to H_0$ to a morphism of connected–étale extensions
$E_G \to E_H$ over an Artinian local $\Lambda$-algebra $A$. -/
@[ext]
structure ExtHomLift {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (f : OrdinaryBTHom G₀ H₀)
    (E_G : ConnectedEtaleExtension G₀ A)
    (E_H : ConnectedEtaleExtension H₀ A) : Type (max u v) where
  /-- The underlying $\mathbb{Z}_p$-linear morphism of extension carriers. -/
  toLinearMap : E_G.carrier →ₗ[ℤ_[p]] E_H.carrier
  /-- Compatibility with the inclusions of the connected (multiplicative) subgroups. -/
  comm_incl : ∀ m : MultGroup G₀ A, toLinearMap (E_G.incl m) = E_H.incl (f.onMultGroup A m)
  /-- Compatibility with the projections to the étale quotients. -/
  comm_proj : ∀ e : E_G.carrier, E_H.proj (toLinearMap e) = f.onEtaleGroup (E_G.proj e)

/-- **Rigidity / Uniqueness of Morphism Lifts**: there is at most one lift of $f : G_0 \to H_0$
between two connected–étale extensions $E_G$ and $E_H$ over an Artinian local algebra $A$. -/
theorem extHomLift_unique {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    {f : OrdinaryBTHom G₀ H₀}
    {E_G : ConnectedEtaleExtension G₀ A} {E_H : ConnectedEtaleExtension H₀ A}
    (L₁ L₂ : ExtHomLift f E_G E_H) : L₁ = L₂ := by
  ext e
  set N := FormalGmAdd.expBound p A
  obtain ⟨v, hv⟩ := etaleQuotMap_surjective G₀ (E_G.proj e)
  let w : EtaleRational G₀ := (((p : ℚ_[p]) ^ N)⁻¹ : ℚ_[p]) • v
  obtain ⟨e', he'⟩ := E_G.proj_surjective (etaleQuotMap G₀ w)
  have hproj_eq : E_G.proj (((p : ℤ_[p]) ^ N) • e') = E_G.proj e := by
    rw [map_smul, he', ← map_smul, p_pow_smul_inv_smul_etaleRational G₀ N v, hv]
  have hker : e - ((p : ℤ_[p]) ^ N) • e' ∈ LinearMap.ker E_G.proj := by
    rw [LinearMap.mem_ker, map_sub, hproj_eq, sub_self]
  rw [← E_G.exact] at hker
  obtain ⟨m, hm⟩ := hker
  have hde : L₁.toLinearMap e - L₂.toLinearMap e =
      ((p : ℤ_[p]) ^ N) • (L₁.toLinearMap e' - L₂.toLinearMap e') := by
    have hsub : e = E_G.incl m + ((p : ℤ_[p]) ^ N) • e' := by
      rw [hm]
      abel
    conv_lhs => rw [hsub]
    rw [map_add, map_add, map_smul, map_smul, L₁.comm_incl m, L₂.comm_incl m, smul_sub]
    abel
  have hkerH : L₁.toLinearMap e' - L₂.toLinearMap e' ∈ LinearMap.ker E_H.proj := by
    rw [LinearMap.mem_ker, map_sub, L₁.comm_proj, L₂.comm_proj, sub_self]
  rw [← E_H.exact] at hkerH
  obtain ⟨m', hm'⟩ := hkerH
  have hzero : L₁.toLinearMap e - L₂.toLinearMap e = 0 := by
    rw [hde, ← hm', ← map_smul, MultGroup.p_pow_expBound_smul_eq_zero H₀ A m', map_zero]
  exact sub_eq_zero.mp hzero

/-- Any lift `L : ExtHomLift f E_G E_H` commutes with Drinfeld's canonical rational lifts. -/
theorem extHomLift_drinfeldLift {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    {f : OrdinaryBTHom G₀ H₀}
    {E_G : ConnectedEtaleExtension G₀ A} {E_H : ConnectedEtaleExtension H₀ A}
    (L : ExtHomLift f E_G E_H) (v : EtaleRational G₀) :
    L.toLinearMap (E_G.drinfeldLift v) = E_H.drinfeldLift (f.onEtaleRational v) := by
  set N := FormalGmAdd.expBound p A
  let w : EtaleRational G₀ := (((p : ℚ_[p]) ^ N)⁻¹ : ℚ_[p]) • v
  have hproj : E_H.proj (L.toLinearMap (E_G.drinfeldLift w)) =
      E_H.proj (E_H.drinfeldLift (f.onEtaleRational w)) := by
    rw [L.comm_proj, E_G.proj_drinfeldLift, E_H.proj_drinfeldLift,
      OrdinaryBTHom.onEtaleGroup_etaleQuotMap]
  have hsmul := E_H.p_pow_expBound_smul_eq_of_proj_eq hproj
  have hw : ((p : ℤ_[p]) ^ N) • w = v := p_pow_smul_inv_smul_etaleRational G₀ N v
  calc L.toLinearMap (E_G.drinfeldLift v)
      = L.toLinearMap (E_G.drinfeldLift (((p : ℤ_[p]) ^ N) • w)) := by rw [hw]
    _ = ((p : ℤ_[p]) ^ N) • L.toLinearMap (E_G.drinfeldLift w) := by rw [map_smul, map_smul]
    _ = ((p : ℤ_[p]) ^ N) • E_H.drinfeldLift (f.onEtaleRational w) := hsmul
    _ = E_H.drinfeldLift (f.onEtaleRational (((p : ℤ_[p]) ^ N) • w)) := by
          rw [← map_smul, ← map_smul]
    _ = E_H.drinfeldLift (f.onEtaleRational v) := by rw [hw]

/-- Necessity in Katz's morphism lifting criterion: if `f` lifts to `L : ExtHomLift f E_G E_H`,
then $q_{E_H/A}(f^{\mathrm{\acute{e}t}}(x), y) = q_{E_G/A}(x, (f^\vee)^{\mathrm{\acute{e}t}}(y))$.
-/
theorem qPairing_eq_of_extHomLift {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    {f : OrdinaryBTHom G₀ H₀}
    {E_G : ConnectedEtaleExtension G₀ A} {E_H : ConnectedEtaleExtension H₀ A}
    (L : ExtHomLift f E_G E_H) (x : G₀.EtaleTate) (y : H₀.DualEtaleTate) :
    qPairing (DeformationClass.mk E_H) (f.etaleMap x) y =
      qPairing (DeformationClass.mk E_G) x (f.dualMap y) := by
  have hincl : E_H.incl (E_H.extensionHom (f.etaleMap x)) =
      E_H.incl (f.onMultGroup A (E_G.extensionHom x)) := by
    rw [E_H.incl_extensionHom, ← OrdinaryBTHom.onEtaleRational_etaleLatticeMap,
      ← extHomLift_drinfeldLift L, ← E_G.incl_extensionHom, L.comm_incl]
  have hhom : E_H.extensionHom (f.etaleMap x) = f.onMultGroup A (E_G.extensionHom x) :=
    E_H.incl_injective hincl
  rw [qPairing_mk, qPairing_mk]
  exact congrArg (fun m : MultGroup H₀ A ↦ (m y).toFormalGm) hhom

/-- **Katz's Morphism Lifting Criterion (Extension Level)**: a morphism $f : G_0 \to H_0$ lifts
to a morphism of connected–étale extensions $E_G \to E_H$ over $A$ if and only if
$q_{E_H/A}(f^{\mathrm{\acute{e}t}}(x), y) = q_{E_G/A}(x, (f^\vee)^{\mathrm{\acute{e}t}}(y))$
for all $x \in T_p(G_0^{\mathrm{\acute{e}t}})$ and
$y \in T_p((H_0^\vee)^{\mathrm{\acute{e}t}})$. -/
theorem nonempty_extHomLift_iff_qPairing_eq {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (f : OrdinaryBTHom G₀ H₀)
    (E_G : ConnectedEtaleExtension G₀ A) (E_H : ConnectedEtaleExtension H₀ A) :
    Nonempty (ExtHomLift f E_G E_H) ↔
      ∀ x y, qPairing (DeformationClass.mk E_H) (f.etaleMap x) y =
        qPairing (DeformationClass.mk E_G) x (f.dualMap y) := by
  constructor
  · rintro ⟨L⟩ x y
    exact qPairing_eq_of_extHomLift L x y
  · intro hq
    have hcompat : ∀ x : G₀.EtaleTate,
        f.onMultGroup A (E_G.extensionHom x) = E_H.extensionHom (f.etaleMap x) := fun x ↦
      LinearMap.ext fun y ↦ FormalGmAdd.ext <| by
        simpa [qPairing_mk] using (hq x y).symm
    let πG : MultGroup G₀ A × EtaleRational G₀ →ₗ[ℤ_[p]] E_G.carrier :=
      E_G.incl.coprod E_G.drinfeldLift
    let πH : MultGroup G₀ A × EtaleRational G₀ →ₗ[ℤ_[p]] E_H.carrier :=
      (E_H.incl.comp (f.onMultGroup A)).coprod (E_H.drinfeldLift.comp f.onEtaleRational)
    have hπG_surj : Function.Surjective πG := by
      intro e
      obtain ⟨v, hv⟩ := etaleQuotMap_surjective G₀ (E_G.proj e)
      have hker : e - E_G.drinfeldLift v ∈ LinearMap.ker E_G.proj := by
        rw [LinearMap.mem_ker, map_sub, E_G.proj_drinfeldLift, hv, sub_self]
      rw [← E_G.exact] at hker
      obtain ⟨m, hm⟩ := hker
      refine ⟨(m, v), ?_⟩
      change E_G.incl m + E_G.drinfeldLift v = e
      rw [hm]
      abel
    have hker_le : LinearMap.ker πG ≤ LinearMap.ker πH := by
      rintro ⟨m, v⟩ hmv
      rw [LinearMap.mem_ker] at hmv ⊢
      have hv_ker : v ∈ LinearMap.ker (etaleQuotMap G₀) := by
        rw [LinearMap.mem_ker]
        have h0 := congrArg E_G.proj hmv
        simpa [πG, E_G.proj_incl, E_G.proj_drinfeldLift] using h0
      rw [ker_etaleQuotMap] at hv_ker
      obtain ⟨x, rfl⟩ := hv_ker
      have hm_eq : m + E_G.extensionHom x = 0 := E_G.incl_injective <| by
        rw [map_add, E_G.incl_extensionHom, map_zero]
        exact hmv
      have hm_neg : m = -E_G.extensionHom x := eq_neg_of_add_eq_zero_left hm_eq
      change E_H.incl (f.onMultGroup A m) +
          E_H.drinfeldLift (f.onEtaleRational (etaleLatticeMap G₀ x)) = 0
      rw [hm_neg, map_neg, map_neg, hcompat x, OrdinaryBTHom.onEtaleRational_etaleLatticeMap,
        ← E_H.incl_extensionHom, neg_add_cancel]
    let eQuot := LinearMap.quotKerEquivOfSurjective πG hπG_surj
    let Lmap : E_G.carrier →ₗ[ℤ_[p]] E_H.carrier :=
      (Submodule.liftQ (LinearMap.ker πG) πH hker_le).comp eQuot.symm.toLinearMap
    have hL_apply : ∀ m v, Lmap (E_G.incl m + E_G.drinfeldLift v) =
        E_H.incl (f.onMultGroup A m) + E_H.drinfeldLift (f.onEtaleRational v) := fun m v ↦ by
      have hq : eQuot (Submodule.Quotient.mk (m, v)) = E_G.incl m + E_G.drinfeldLift v := rfl
      rw [← hq]
      change Submodule.liftQ (LinearMap.ker πG) πH hker_le
        (eQuot.symm (eQuot (Submodule.Quotient.mk (m, v)))) = _
      rw [eQuot.symm_apply_apply]
      rfl
    refine ⟨{
      toLinearMap := Lmap
      comm_incl := fun m ↦ by
        have h := hL_apply m 0
        simpa using h
      comm_proj := fun e ↦ by
        obtain ⟨⟨m, v⟩, rfl⟩ := hπG_surj e
        change E_H.proj (Lmap (E_G.incl m + E_G.drinfeldLift v)) =
          f.onEtaleGroup (E_G.proj (E_G.incl m + E_G.drinfeldLift v))
        rw [hL_apply m v, map_add, map_add, E_H.proj_incl, E_G.proj_incl, zero_add, zero_add,
          E_H.proj_drinfeldLift, E_G.proj_drinfeldLift, OrdinaryBTHom.onEtaleGroup_etaleQuotMap]
    }⟩

/-- A morphism $f : G_0 \to H_0$ lifts between deformation classes $G \in \mathrm{Def}(G_0)(A)$
and $H \in \mathrm{Def}(H_0)(A)$ if there exist representative connected–étale extensions admitting
a lift `ExtHomLift f E_G E_H`. -/
def DeformationClass.Lifts {G₀ H₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (f : OrdinaryBTHom G₀ H₀) (G : DeformationClass G₀ A) (H : DeformationClass H₀ A) : Prop :=
  ∃ (E_G : ConnectedEtaleExtension G₀ A) (E_H : ConnectedEtaleExtension H₀ A),
    DeformationClass.mk E_G = G ∧ DeformationClass.mk E_H = H ∧ Nonempty (ExtHomLift f E_G E_H)

/-- **Katz's Morphism Lifting Criterion (Deformation Class Level)**: a morphism $f : G_0 \to H_0$
lifts from $G$ to $H$ over $A$ if and only if
$q_{H/A}(f^{\mathrm{\acute{e}t}}(x), y) = q_{G/A}(x, (f^\vee)^{\mathrm{\acute{e}t}}(y))$
for all $x, y$. -/
@[simp, grind =]
theorem DeformationClass.lifts_iff_qPairing_eq {G₀ H₀ : OrdinaryBTGroup.{u} p}
    {A : ArtinLocalAlg Λ k} (f : OrdinaryBTHom G₀ H₀)
    (G : DeformationClass G₀ A) (H : DeformationClass H₀ A) :
    DeformationClass.Lifts f G H ↔
      ∀ x y, qPairing H (f.etaleMap x) y = qPairing G x (f.dualMap y) := by
  constructor
  · rintro ⟨E_G, E_H, rfl, rfl, hL⟩
    exact (nonempty_extHomLift_iff_qPairing_eq f E_G E_H).mp hL
  · intro hq
    obtain ⟨E_G, rfl⟩ := DeformationClass.mk_surjective G₀ A G
    obtain ⟨E_H, rfl⟩ := DeformationClass.mk_surjective H₀ A H
    exact ⟨E_G, E_H, rfl, rfl, (nonempty_extHomLift_iff_qPairing_eq f E_G E_H).mpr hq⟩

/-- Functoriality of morphism lifting under base change `φ : A ⟶ B`. -/
theorem DeformationClass.Lifts.map {G₀ H₀ : OrdinaryBTGroup.{u} p} {A B : ArtinLocalAlg Λ k}
    (φ : A ⟶ B) {f : OrdinaryBTHom G₀ H₀}
    {G : DeformationClass G₀ A} {H : DeformationClass H₀ A}
    (h : DeformationClass.Lifts f G H) :
    DeformationClass.Lifts f (DeformationClass.map φ G) (DeformationClass.map φ H) := by
  rw [DeformationClass.lifts_iff_qPairing_eq] at h ⊢
  intro x y
  rw [qPairing_map, qPairing_map, h x y]

end MorphismLifting

/-! ### Canonical Lifting and Frobenius Characterization -/

section CanonicalLift

variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- The **Serre–Tate canonical lifting** of an ordinary Barsotti–Tate group $G_0$ over an Artinian
local $\Lambda$-algebra $A$: the split connected–étale extension class with trivial Serre–Tate
pairing $q \equiv 1$. -/
noncomputable def canonicalLift (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    DeformationClass G₀ A :=
  0

@[simp, grind =]
theorem qPairing_canonicalLift {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing (canonicalLift G₀ A) x y = 1 :=
  qPairing_zero_deformation x y

@[simp, grind =]
theorem canonicalLift_map {G₀ : OrdinaryBTGroup.{u} p} {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    DeformationClass.map f (canonicalLift G₀ A) = canonicalLift G₀ B := by
  apply deformationClass_ext_qPairing
  intro x y
  simp

@[simp, grind =]
theorem dualDeformation_canonicalLift (G₀ : OrdinaryBTGroup.{u} p) (A : ArtinLocalAlg Λ k) :
    dualDeformation (canonicalLift G₀ A) = canonicalLift G₀.dual A :=
  dualDeformation_zero G₀ A

/-- A deformation equals the canonical lifting if and only if its Serre–Tate pairing is identically
$1$. -/
theorem eq_canonicalLift_iff_qPairing_eq_one {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) :
    G = canonicalLift G₀ A ↔ ∀ x y, qPairing G x y = 1 := by
  constructor
  · rintro rfl x y
    exact qPairing_canonicalLift x y
  · intro h
    apply deformationClass_ext_qPairing
    intro x y
    rw [h x y, qPairing_canonicalLift]

/-- In `FormalGmAdd A`, if `x = p • x` then `x = 0`, since `p^N • x = 0` for `N = expBound p A`. -/
private theorem eq_zero_of_p_smul_eq {A : ArtinLocalAlg Λ k} {x : FormalGmAdd A}
    (hx : (p : ℤ_[p]) • x = x) : x = 0 := by
  have hpow : ∀ n : ℕ, ((p : ℤ_[p]) ^ n) • x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, hx]
  have h0 := hpow (FormalGmAdd.expBound p A)
  rw [FormalGmAdd.p_pow_expBound_smul_eq_zero] at h0
  exact h0.symm

/-- **Characterization of the Canonical Lifting (Serre–Tate / Katz)**: for any deformation
$G \in \mathrm{Def}(G_0)(A)$, the following four conditions are equivalent:
1. $G$ is the canonical lifting `canonicalLift G₀ A`;
2. the Serre–Tate pairing satisfies $q_{G/A}(x, y) = 1$ for all $x, y$;
3. every endomorphism $f : G_0 \to G_0$ lifts to an endomorphism of $G$;
4. the Frobenius endomorphism `OrdinaryBTHom.frobeniusEndo G₀` lifts to an endomorphism of $G$. -/
theorem canonicalLift_tfae {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) :
    List.TFAE
      [ G = canonicalLift G₀ A,
        ∀ x y, qPairing G x y = 1,
        ∀ f : OrdinaryBTHom G₀ G₀, DeformationClass.Lifts f G G,
        DeformationClass.Lifts (OrdinaryBTHom.frobeniusEndo G₀) G G ] := by
  tfae_have 1 → 2 := (eq_canonicalLift_iff_qPairing_eq_one G).mp
  tfae_have 2 → 3 := fun hq f ↦ by
    rw [DeformationClass.lifts_iff_qPairing_eq]
    intro x y
    rw [hq, hq]
  tfae_have 3 → 4 := fun hall ↦ hall (OrdinaryBTHom.frobeniusEndo G₀)
  tfae_have 4 → 1 := fun hfrob ↦ by
    rw [DeformationClass.lifts_iff_qPairing_eq] at hfrob
    rw [eq_canonicalLift_iff_qPairing_eq_one]
    intro x y
    have hq := hfrob x y
    simp only [OrdinaryBTHom.frobeniusEndo_etaleMap, OrdinaryBTHom.frobeniusEndo_dualMap,
      LinearMap.id_apply, LinearMap.smul_apply] at hq
    have hadd : (p : ℤ_[p]) • FormalGmAdd.ofFormalGm (qPairing G x y) =
        FormalGmAdd.ofFormalGm (qPairing G x y) := by
      apply FormalGmAdd.ext
      rw [← qPairing_smul_right G (p : ℤ_[p]) x y, FormalGmAdd.toFormalGm_ofFormalGm]
      exact hq.symm
    have hzero := eq_zero_of_p_smul_eq hadd
    have h1 := congrArg FormalGmAdd.toFormalGm hzero
    simpa [FormalGmAdd.toFormalGm_ofFormalGm] using h1
  tfae_finish

/-- **Uniqueness of the Frobenius-Lifting Canonical Lift**: over any Artinian local
$\Lambda$-algebra $A$, there is a unique deformation $G \in \mathrm{Def}(G_0)(A)$ to which the
Frobenius endomorphism lifts, namely `canonicalLift G₀ A`. -/
theorem existsUnique_canonicalLift_of_frobenius (G₀ : OrdinaryBTGroup.{u} p)
    (A : ArtinLocalAlg Λ k) :
    ∃! G : DeformationClass G₀ A,
      DeformationClass.Lifts (OrdinaryBTHom.frobeniusEndo G₀) G G := by
  refine ⟨canonicalLift G₀ A, ?_, ?_⟩
  · exact ((canonicalLift_tfae (canonicalLift G₀ A)).out 1 4).mp rfl
  · intro G hG
    exact ((canonicalLift_tfae G).out 4 1).mp hG

end CanonicalLift

/-! ### Principal Polarizations and the Symmetric Formal Subtorus -/

section PrincipalPolarization

variable {p : ℕ} [Fact p.Prime]

/-- A principal polarization $\lambda_0 : G_0 \xrightarrow{\sim} G_0^\vee$ on an ordinary
Barsotti–Tate group $G_0$, given by a $\mathbb{Z}_p$-linear isomorphism
$\lambda_0^{\mathrm{\acute{e}t}} : T_p(G_0^{\mathrm{\acute{e}t}}) \xrightarrow{\sim}
T_p((G_0^\vee)^{\mathrm{\acute{e}t}})$ (self-dual under Cartier duality). -/
@[ext]
structure PrincipalPolarization (G₀ : OrdinaryBTGroup.{u} p) : Type u where
  /-- The $\mathbb{Z}_p$-linear isomorphism between the étale and dual-étale Tate modules. -/
  toLinearEquiv : G₀.EtaleTate ≃ₗ[ℤ_[p]] G₀.DualEtaleTate

namespace PrincipalPolarization

/-- View a principal polarization as a self-dual morphism $G_0 \to G_0^\vee$. -/
def toHom {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀) :
    OrdinaryBTHom G₀ G₀.dual where
  etaleMap := lam.toLinearEquiv.toLinearMap
  dualMap := lam.toLinearEquiv.toLinearMap

@[simp, grind =]
theorem toHom_etaleMap {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀) :
    lam.toHom.etaleMap = lam.toLinearEquiv.toLinearMap := by rfl

@[simp, grind =]
theorem toHom_dualMap {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀) :
    lam.toHom.dualMap = lam.toLinearEquiv.toLinearMap := by rfl

variable (p) in
/-- Standard principal polarization on `OrdinaryBTGroup.standard p g g` given by the identity on
`Fin g → ℤ_[p]`. -/
noncomputable def standard (g : ℕ) :
    PrincipalPolarization (OrdinaryBTGroup.standard p g g) where
  toLinearEquiv := LinearEquiv.refl ℤ_[p] (Fin g → ℤ_[p])

variable (p) in
@[simp, grind =]
theorem standard_toLinearEquiv (g : ℕ) :
    (standard p g).toLinearEquiv = LinearEquiv.refl ℤ_[p] (Fin g → ℤ_[p]) := by rfl

end PrincipalPolarization

/-- Upper-triangular symmetric index set $\{(i, j) \in \mathrm{Fin}\, g \times \mathrm{Fin}\, g
\mid i \le j\}$ parametrizing symmetric $g \times g$ matrices. -/
@[ext]
structure SymmetricIndex (g : ℕ) : Type where
  /-- Row index $i \in \mathrm{Fin}\, g$. -/
  row : Fin g
  /-- Column index $j \in \mathrm{Fin}\, g$. -/
  col : Fin g
  /-- Upper-triangularity condition $i \le j$. -/
  le : row ≤ col
  deriving DecidableEq

/-- Equivalence between `SymmetricIndex g` and the upper-triangular subtype of `Fin g × Fin g`. -/
def SymmetricIndex.equivSubtype (g : ℕ) :
    SymmetricIndex g ≃ { ij : Fin g × Fin g // ij.1 ≤ ij.2 } where
  toFun s := ⟨(s.row, s.col), s.le⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance SymmetricIndex.instFintype (g : ℕ) : Fintype (SymmetricIndex g) :=
  Fintype.ofEquiv { ij : Fin g × Fin g // ij.1 ≤ ij.2 } (SymmetricIndex.equivSubtype g).symm

/-- Cardinality of the upper-triangular symmetric index set: $|\mathrm{SymmetricIndex}\, g| =
g (g + 1) / 2$. -/
theorem card_symmetricIndex (g : ℕ) :
    Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  have h1 : Fintype.card (SymmetricIndex g) =
      ∑ j : Fin g, (Finset.univ.filter (fun i : Fin g ↦ i ≤ j)).card := by
    rw [Fintype.card_congr (SymmetricIndex.equivSubtype g), Fintype.card_subtype]
    let f : Fin g → Finset (Fin g × Fin g) := fun j ↦
      (Finset.univ.filter (fun i : Fin g ↦ i ≤ j)).image (fun i ↦ (i, j))
    have hpart : (Finset.univ.filter (fun ij : Fin g × Fin g ↦ ij.1 ≤ ij.2)) =
        Finset.univ.biUnion f := by
      ext ⟨i, j⟩
      simp [f]
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨i, j⟩ h₁ h₂
      simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at h₁ h₂
      obtain ⟨_, _, rfl, rfl⟩ := h₁
      obtain ⟨_, _, _, hjj⟩ := h₂
      exact hne hjj.symm
  rw [h1]
  have hfilter : ∀ j : Fin g, (Finset.univ.filter (fun i : Fin g ↦ i ≤ j)).card = j.val + 1 := by
    intro j
    have heq : Finset.univ.filter (fun i : Fin g ↦ i ≤ j) = Finset.Iic j := by
      ext i
      simp
    rw [heq, Fin.card_Iic]
  simp_rw [hfilter]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ n + 1) g]
  clear h1 hfilter
  induction g with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

section PolarizedFunctor

variable {Λ : Type*} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

/-- A deformation $G \in \mathrm{Def}(G_0)(A)$ is **polarized** with respect to
$\lambda_0 : G_0 \xrightarrow{\sim} G_0^\vee$ if $\lambda_0$ lifts to a morphism
$G \to G^\vee$ over $A$. -/
def IsPolarizedDeformation {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀)
    {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) : Prop :=
  DeformationClass.Lifts lam.toHom G (dualDeformation G)

/-- **Symmetry Criterion for Principal Polarizations (Katz)**: a principal polarization
$\lambda_0 : G_0 \xrightarrow{\sim} G_0^\vee$ lifts to a deformation $G$ over $A$ if and only if
the Serre–Tate pairing is symmetric with respect to $\lambda_0$:
$q_{G/A}(x, \lambda_0(y)) = q_{G/A}(y, \lambda_0(x))$ for all
$x, y \in T_p(G_0^{\mathrm{\acute{e}t}})$. -/
@[simp, grind =]
theorem isPolarizedDeformation_iff_qPairing_symm {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {A : ArtinLocalAlg Λ k} (G : DeformationClass G₀ A) :
    IsPolarizedDeformation lam G ↔
      ∀ x y : G₀.EtaleTate,
        qPairing G x (lam.toLinearEquiv y) = qPairing G y (lam.toLinearEquiv x) := by
  rw [IsPolarizedDeformation, DeformationClass.lifts_iff_qPairing_eq]
  constructor
  · intro h x y
    have hxy := h x y
    exact hxy.symm.trans (qPairing_dualDeformation G (lam.toLinearEquiv x) y)
  · intro h x y
    exact (qPairing_dualDeformation G (lam.toLinearEquiv x) y).trans (h x y).symm

/-- The canonical lifting is always principally polarized for every principal polarization. -/
theorem isPolarizedDeformation_canonicalLift {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) (A : ArtinLocalAlg Λ k) :
    IsPolarizedDeformation lam (canonicalLift G₀ A) := by
  rw [isPolarizedDeformation_iff_qPairing_symm]
  intro x y
  simp

/-- Functoriality of polarized deformations under morphisms in `ArtinLocalAlg Λ k`. -/
theorem isPolarizedDeformation_map {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀)
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {G : DeformationClass G₀ A}
    (hG : IsPolarizedDeformation lam G) :
    IsPolarizedDeformation lam (DeformationClass.map f G) := by
  rw [isPolarizedDeformation_iff_qPairing_symm] at hG ⊢
  intro x y
  rw [qPairing_map, qPairing_map, hG x y]

/-- Sum of two polarized deformations is polarized. -/
theorem isPolarizedDeformation_add {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀)
    {A : ArtinLocalAlg Λ k} {G₁ G₂ : DeformationClass G₀ A}
    (h₁ : IsPolarizedDeformation lam G₁) (h₂ : IsPolarizedDeformation lam G₂) :
    IsPolarizedDeformation lam (G₁ + G₂) := by
  rw [isPolarizedDeformation_iff_qPairing_symm] at h₁ h₂ ⊢
  intro x y
  rw [qPairing_add_deformation, qPairing_add_deformation, h₁ x y, h₂ x y]

/-- $\mathbb{Z}_p$-scalar multiple of a polarized deformation is polarized. -/
theorem isPolarizedDeformation_smul {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀)
    {A : ArtinLocalAlg Λ k} (a : ℤ_[p]) {G : DeformationClass G₀ A}
    (hG : IsPolarizedDeformation lam G) :
    IsPolarizedDeformation lam (a • G) := by
  rw [isPolarizedDeformation_iff_qPairing_symm] at hG ⊢
  intro x y
  have hsmul : ∀ u v, qPairing (a • G) u v =
      (a • FormalGmAdd.ofFormalGm (qPairing G u v)).toFormalGm := fun u v ↦ by
    rw [← DeformationClass.ofExtensionHom_toExtensionHom (a • G),
      DeformationClass.toExtensionHom_smul, qPairing_ofExtensionHom]
    conv_rhs => rw [← DeformationClass.ofExtensionHom_toExtensionHom G, qPairing_ofExtensionHom]
    simp [FormalGmAdd.ofFormalGm_toFormalGm]
  rw [hsmul, hsmul, hG x y]

/-- The subtype of polarized deformations of `(G₀, lam)` over `A`. -/
abbrev PolarizedDeformation {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀)
    (A : ArtinLocalAlg Λ k) : Type (max u v) :=
  { G : DeformationClass G₀ A // IsPolarizedDeformation lam G }

variable (Λ k) in
/-- The polarized Serre–Tate deformation functor
$\mathrm{Def}(G_0, \lambda_0) : \mathcal{C}_\Lambda \to \mathbf{Type}$. -/
@[expose]
noncomputable def polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) : ArtinLocalAlg Λ k ⥤ Type (max u v) where
  obj A := PolarizedDeformation lam A
  map f := TypeCat.ofHom fun G ↦ ⟨DeformationClass.map f G.1, isPolarizedDeformation_map lam f G.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun G ↦ Subtype.ext (DeformationClass.map_id G.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun G ↦
    Subtype.ext (DeformationClass.map_comp f g G.1)

/-- Internal helper relating `qPairing` to `DeformationClass.toExtensionHom` without unfolding. -/
private theorem qPairing_eq_toExtensionHom {G₀ : OrdinaryBTGroup.{u} p} {A : ArtinLocalAlg Λ k}
    (G : DeformationClass G₀ A) (x : G₀.EtaleTate) (y : G₀.DualEtaleTate) :
    qPairing G x y = (DeformationClass.toExtensionHom G x y).toFormalGm := by
  conv_lhs => rw [← DeformationClass.ofExtensionHom_toExtensionHom G]
  exact qPairing_ofExtensionHom _ x y

/-- Symmetric coordinate bijection identifying $\mathrm{Def}(G_0, \lambda_0)(A)$ with the
upper-triangular formal torus $\mathrm{SymmetricIndex}\, g \to \widehat{\mathbb{G}}_m(A)$
relative to a $\mathbb{Z}_p$-basis of $T_p(G_0^{\mathrm{\acute{e}t}})$. -/
noncomputable def polarizedCoordEquiv {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) (A : ArtinLocalAlg Λ k) :
    PolarizedDeformation lam A ≃ (ULift.{u} (SymmetricIndex g) → FormalGm A) := by
  let b₂ : Module.Basis (Fin g) ℤ_[p] G₀.DualEtaleTate := b.map lam.toLinearEquiv
  let symMat : (ULift.{u} (SymmetricIndex g) → FormalGm A) → (Fin g × Fin g → FormalGm A) :=
    fun q ij ↦ if h : ij.1 ≤ ij.2 then q ⟨⟨ij.1, ij.2, h⟩⟩ else q ⟨⟨ij.2, ij.1, le_of_not_ge h⟩⟩
  have hsymMat : ∀ q i j, symMat q (i, j) = symMat q (j, i) := fun q i j ↦ by
    by_cases h : i ≤ j
    · by_cases h' : j ≤ i
      · have hij : i = j := le_antisymm h h'
        subst hij
        rfl
      · simp [symMat, h, h']
    · have h' : j ≤ i := le_of_not_ge h
      simp [symMat, h, h']
  refine
    { toFun := fun G s ↦ qPairing G.1 (b s.down.row) (b₂ s.down.col)
      invFun := fun q ↦ ⟨(serreTateCoordEquiv b b₂ A).symm (symMat q), by
        rw [isPolarizedDeformation_iff_qPairing_symm]
        intro x y
        let G := (serreTateCoordEquiv b b₂ A).symm (symMat q)
        have hbasis : ∀ i j : Fin g,
            DeformationClass.toExtensionHom G (b i) (lam.toLinearEquiv (b j)) =
              DeformationClass.toExtensionHom G (b j) (lam.toLinearEquiv (b i)) := fun i j ↦ by
          apply FormalGmAdd.ext
          rw [← qPairing_eq_toExtensionHom, ← qPairing_eq_toExtensionHom]
          have hij : qPairing G (b i) (b₂ j) = symMat q (i, j) := by
            simpa [serreTateCoordEquiv_apply] using
              congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply (symMat q)) (i, j)
          have hji : qPairing G (b j) (b₂ i) = symMat q (j, i) := by
            simpa [serreTateCoordEquiv_apply] using
              congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply (symMat q)) (j, i)
          exact hij.trans ((hsymMat q i j).trans hji.symm)
        rw [qPairing_eq_toExtensionHom, qPairing_eq_toExtensionHom]
        apply congrArg FormalGmAdd.toFormalGm
        have hlin : ∀ u v : G₀.EtaleTate,
            DeformationClass.toExtensionHom G u (lam.toLinearEquiv v) =
              ∑ i, ∑ j, (b.repr u i * b.repr v j) •
                DeformationClass.toExtensionHom G (b i) (lam.toLinearEquiv (b j)) := fun u v ↦ by
          conv_lhs => rw [← b.sum_repr u]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← b.sum_repr v]
          simp only [map_sum, map_smul, Finset.smul_sum, mul_smul]
        rw [hlin x y, hlin y x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, hbasis j i]⟩
      left_inv := fun ⟨G, hG⟩ ↦ Subtype.ext <| by
        apply (serreTateCoordEquiv b b₂ A).injective
        rw [(serreTateCoordEquiv b b₂ A).apply_symm_apply]
        funext ⟨i, j⟩
        by_cases h : i ≤ j
        · simp [symMat, h]
        · have hsym := (isPolarizedDeformation_iff_qPairing_symm lam G).mp hG (b j) (b i)
          simp only [symMat, h, ↓reduceDIte, serreTateCoordEquiv_apply]
          exact hsym
      right_inv := fun q ↦ by
        funext ⟨⟨i, j, hij⟩⟩
        change qPairing ((serreTateCoordEquiv b b₂ A).symm (symMat q)) (b i) (b₂ j) =
          q ⟨⟨i, j, hij⟩⟩
        have h := congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply (symMat q)) (i, j)
        simpa [symMat, hij] using h }

@[simp, grind =]
theorem polarizedCoordEquiv_apply {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) (A : ArtinLocalAlg Λ k)
    (G : PolarizedDeformation lam A) (s : ULift.{u} (SymmetricIndex g)) :
    polarizedCoordEquiv lam b A G s =
      qPairing G.1 (b s.down.row) (lam.toLinearEquiv (b s.down.col)) := by
  rfl

variable (Λ k) in
/-- **Symmetric Formal Subtorus Theorem**: for a principally polarized ordinary Barsotti–Tate
group `(G₀, lam)` of dimension $g$, the polarized deformation functor
$\mathrm{Def}(G_0, \lambda_0)$ is naturally isomorphic to the $g(g+1)/2$-dimensional symmetric
formal torus $\widehat{\mathbb{G}}_m^{\,\mathrm{SymmetricIndex}\, g}$. -/
noncomputable def polarizedFormalTorusNatIso {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) :
    polarizedDeformationFunctor Λ k lam ≅
      formalTorusFunctor Λ k (ULift.{u} (SymmetricIndex g)) :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (polarizedCoordEquiv lam b A))
    (fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun G ↦ by
      let G' : PolarizedDeformation lam A := G
      funext s
      change polarizedCoordEquiv lam b B
          ⟨DeformationClass.map f G'.1, isPolarizedDeformation_map lam f G'.2⟩ s =
        FormalGm.map f (polarizedCoordEquiv lam b A G' s)
      rw [polarizedCoordEquiv_apply, polarizedCoordEquiv_apply, qPairing_map])

/-- The polarized deformation functor satisfies Schlessinger's condition $(H_0)$. -/
theorem hasSchlessingerH0_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) :
    HasSchlessingerH0 (polarizedDeformationFunctor Λ k lam) := by
  rw [hasSchlessingerH0_iff]
  have h0 := (hasSchlessingerH0_iff _).mp (hasSchlessingerH0_deformationFunctor Λ k G₀)
  rcases h0 with ⟨u⟩
  exact ⟨{
    default := ⟨canonicalLift G₀ (ArtinLocalAlg.residue Λ k),
      isPolarizedDeformation_canonicalLift lam _⟩
    uniq := fun G ↦ Subtype.ext ((u.uniq G.1).trans (u.uniq _).symm)
  }⟩

/-- Instance providing `HasSchlessingerH0` for `polarizedDeformationFunctor Λ k lam`. -/
noncomputable instance instHasSchlessingerH0PolarizedDeformationFunctor
    {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀) :
    HasSchlessingerH0 (polarizedDeformationFunctor Λ k lam) :=
  hasSchlessingerH0_polarizedDeformationFunctor lam

/-- A canonical finite $\mathbb{Z}_p$-basis indexed by `Fin G₀.etaleRank` for `G₀.EtaleTate`. -/
private noncomputable def finBasisEtale (G₀ : OrdinaryBTGroup.{u} p) :
    Module.Basis (Fin G₀.etaleRank) ℤ_[p] G₀.EtaleTate := by
  let b := Module.Free.chooseBasis ℤ_[p] G₀.EtaleTate
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] G₀.EtaleTate) = G₀.etaleRank := by
    rw [OrdinaryBTGroup.etaleRank_eq_finrank, Module.finrank_eq_card_basis b]
  exact b.reindex (Fintype.equivFinOfCardEq hcard)

/-- `polarizedDeformationFunctor` preserves all fiber products along surjections. -/
theorem bijective_schlessingerPullbackMap_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀)
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective
      (schlessingerPullbackMap (polarizedDeformationFunctor Λ k lam) f g hg) := by
  let b := finBasisEtale G₀
  exact bijective_schlessingerPullbackMap_of_iso (polarizedFormalTorusNatIso Λ k lam b).symm f g hg
    (bijective_schlessingerPullbackMap_formalTorus (ULift.{u} (SymmetricIndex G₀.etaleRank)) f g hg)

variable (Λ k) in
/-- Schlessinger's condition $(H_1)$ for `polarizedDeformationFunctor Λ k lam`. -/
theorem hasSchlessingerH1_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) :
    HasSchlessingerH1 (polarizedDeformationFunctor Λ k lam) := by
  rw [hasSchlessingerH1_iff]
  intro A' A'' A f g hg
  exact (bijective_schlessingerPullbackMap_polarizedDeformationFunctor lam f g hg.surjective).2

variable (Λ k) in
/-- Schlessinger's condition $(H_2)$ for `polarizedDeformationFunctor Λ k lam`. -/
theorem hasSchlessingerH2_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) :
    HasSchlessingerH2 (polarizedDeformationFunctor Λ k lam) := by
  rw [hasSchlessingerH2_iff]
  intro A'
  exact bijective_schlessingerPullbackMap_polarizedDeformationFunctor lam A'.toResidue
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k)) _

/-- Instance providing `HasSchlessingerH2` for `polarizedDeformationFunctor Λ k lam`. -/
noncomputable instance instHasSchlessingerH2PolarizedDeformationFunctor
    {G₀ : OrdinaryBTGroup.{u} p} (lam : PrincipalPolarization G₀) :
    HasSchlessingerH2 (polarizedDeformationFunctor Λ k lam) :=
  hasSchlessingerH2_polarizedDeformationFunctor Λ k lam

variable (Λ k) in
/-- Schlessinger's condition $(H_4)$ for `polarizedDeformationFunctor Λ k lam`. -/
theorem hasSchlessingerH4_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) :
    HasSchlessingerH4 (polarizedDeformationFunctor Λ k lam) := by
  rw [hasSchlessingerH4_iff]
  intro A' A f hf
  exact bijective_schlessingerPullbackMap_polarizedDeformationFunctor lam f f hf.surjective

/-- $k$-linear isomorphism between the tangent space of `polarizedDeformationFunctor Λ k lam` and
symmetric coordinate functions `ULift (SymmetricIndex g) → k`. -/
noncomputable def polarizedTangentSpaceEquiv {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) :
    TangentSpace (polarizedDeformationFunctor Λ k lam) ≃ₗ[k]
      (ULift.{u} (SymmetricIndex g) → k) := by
  let A := ArtinLocalAlg.dualNumbers Λ k
  let e : TangentSpace (polarizedDeformationFunctor Λ k lam) ≃
      (ULift.{u} (SymmetricIndex g) → k) :=
    (TangentSpace.equiv (polarizedDeformationFunctor Λ k lam)).trans <|
      (polarizedCoordEquiv lam b A).trans <|
        Equiv.arrowCongr (Equiv.refl _)
          ((oneAddEquivFormalGm A).symm.trans (ArtinLocalAlg.maximalIdealDualNumbersEquiv Λ k))
  have he_apply : ∀ (x : TangentSpace (polarizedDeformationFunctor Λ k lam))
      (s : ULift.{u} (SymmetricIndex g)),
      e x s = (((qPairing x.val.1 (b s.down.row) (lam.toLinearEquiv (b s.down.col))).1.1 :
        TrivSqZeroExt k k) - 1).snd := fun x s ↦ by
    let G : PolarizedDeformation lam A := x.val
    change ArtinLocalAlg.maximalIdealDualNumbersEquiv Λ k
      ((oneAddEquivFormalGm A).symm (polarizedCoordEquiv lam b A G s)) = _
    rw [ArtinLocalAlg.maximalIdealDualNumbersEquiv_apply, oneAddEquivFormalGm_symm_apply_val,
      polarizedCoordEquiv_apply]
  exact
    { toEquiv := e
      map_add' := fun x y ↦ by
        funext s
        simp only [Pi.add_apply]
        let z := (TangentSpace.pullbackEquiv (F := polarizedDeformationFunctor Λ k lam)).symm (x, y)
        have hpair := (TangentSpace.pullbackEquiv
          (F := polarizedDeformationFunctor Λ k lam)).apply_symm_apply (x, y)
        have hz₁ : (polarizedDeformationFunctor Λ k lam).map
            (ArtinLocalAlg.pullbackFst _ _ _) z = x.val :=
          congrArg (fun p ↦ p.1.val) hpair
        have hz₂ : (polarizedDeformationFunctor Λ k lam).map
            (ArtinLocalAlg.pullbackSnd _ _ _) z = y.val :=
          congrArg (fun p ↦ p.2.val) hpair
        have hadd : (x + y).val = (polarizedDeformationFunctor Λ k lam).map
            (ArtinLocalAlg.addDualNumbers Λ k) z :=
          TangentSpace.add_val_of_map (F := polarizedDeformationFunctor Λ k lam) hz₁ hz₂
        have hz₁' : DeformationClass.map (ArtinLocalAlg.pullbackFst _ _ _) z.1 = x.val.1 :=
          congrArg Subtype.val hz₁
        have hz₂' : DeformationClass.map (ArtinLocalAlg.pullbackSnd _ _ _) z.1 = y.val.1 :=
          congrArg Subtype.val hz₂
        have hadd' : (x + y).val.1 =
            DeformationClass.map (ArtinLocalAlg.addDualNumbers Λ k) z.1 :=
          congrArg Subtype.val hadd
        let bi := b s.down.row
        let bj := lam.toLinearEquiv (b s.down.col)
        have h1 : (qPairing x.val.1 bi bj).1.1 =
            (ArtinLocalAlg.pullbackFst _ _ _).hom.left.hom (qPairing z.1 bi bj).1.1 := by
          rw [← hz₁']
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.pullbackFst _ _ _) z.1 bi bj)).trans
              (FormalGm.map_val _ _)
        have h2 : (qPairing y.val.1 bi bj).1.1 =
            (ArtinLocalAlg.pullbackSnd _ _ _).hom.left.hom (qPairing z.1 bi bj).1.1 := by
          rw [← hz₂']
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.pullbackSnd _ _ _) z.1 bi bj)).trans
              (FormalGm.map_val _ _)
        have hadd_val : (qPairing (x + y).val.1 bi bj).1.1 =
            (ArtinLocalAlg.addDualNumbers Λ k).hom.left.hom (qPairing z.1 bi bj).1.1 := by
          rw [hadd']
          exact (congrArg (fun u : FormalGm A ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.addDualNumbers Λ k) z.1 bi bj)).trans
              (FormalGm.map_val _ _)
        change e (x + y) s = e x s + e y s
        rw [he_apply, he_apply, he_apply, hadd_val, h1, h2,
          ArtinLocalAlg.addDualNumbers_hom_left_hom_apply,
          ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
          ArtinLocalAlg.pullbackSnd_hom_left_hom_apply]
        let a₁ : TrivSqZeroExt k k := (qPairing z.1 bi bj).1.1.1.1
        let a₂ : TrivSqZeroExt k k := (qPairing z.1 bi bj).1.1.1.2
        change (TrivSqZeroExt.inl a₁.fst + TrivSqZeroExt.inr (a₁.snd + a₂.snd) -
            (1 : TrivSqZeroExt k k)).snd = (a₁ - 1).snd + (a₂ - 1).snd
        simp
      map_smul' := fun c x ↦ by
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsmul : (c • x).val.1 =
            DeformationClass.map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val.1 :=
          congrArg Subtype.val (TangentSpace.smul_val c x)
        let bi := b s.down.row
        let bj := lam.toLinearEquiv (b s.down.col)
        have hq : (qPairing (c • x).val.1 bi bj).1.1 =
            (ArtinLocalAlg.scaleDualNumbers Λ c).hom.left.hom (qPairing x.val.1 bi bj).1.1 := by
          rw [hsmul]
          exact (congrArg (fun u : FormalGm _ ↦ u.1.1)
            (qPairing_map (ArtinLocalAlg.scaleDualNumbers Λ c) x.val.1 bi bj)).trans
              (FormalGm.map_val _ _)
        change e (c • x) s = c * e x s
        rw [he_apply, he_apply, hq, ArtinLocalAlg.scaleDualNumbers_hom_left_hom_apply]
        let a : TrivSqZeroExt k k := (qPairing x.val.1 bi bj).1.1
        change (TrivSqZeroExt.map (LinearMap.lsmul k k c) a - 1).snd = c * (a - 1).snd
        simp }

variable (Λ k) in
/-- Schlessinger's condition $(H_3)$ (finite-dimensional tangent space) for
`polarizedDeformationFunctor Λ k lam`. -/
theorem hasSchlessingerH3_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) :
    HasSchlessingerH3 (polarizedDeformationFunctor Λ k lam) := by
  let b := finBasisEtale G₀
  rw [hasSchlessingerH3_iff]
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact Module.Finite.equiv (polarizedTangentSpaceEquiv lam b).symm

/-- **Polarized Tangent Space Dimension Formula**: the tangent space of the principally polarized
Serre–Tate deformation functor $\mathrm{Def}(G_0, \lambda_0)$ has $k$-dimension $g(g+1)/2$. -/
theorem finrank_tangentSpace_polarizedDeformationFunctor {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) :
    Module.finrank k (TangentSpace (polarizedDeformationFunctor Λ k lam)) = g * (g + 1) / 2 := by
  rw [(polarizedTangentSpaceEquiv lam b).finrank_eq, Module.finrank_pi, Fintype.card_ulift,
    card_symmetricIndex]

end PolarizedFunctor

section PolarizedProRep

variable {Λ : Type v} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k] [CharP k p]

variable (Λ k) in
/-- **Pro-Representability of the Polarized Deformation Functor**: $\mathrm{Def}(G_0, \lambda_0)$
is naturally isomorphic to $\mathrm{Spf}\, \Lambda[[t_{i, j} \mid i \le j]]$. -/
noncomputable def polarizedProRepNatIso {G₀ : OrdinaryBTGroup.{u} p}
    (lam : PrincipalPolarization G₀) {g : ℕ}
    (b : Module.Basis (Fin g) ℤ_[p] G₀.EtaleTate) :
    formalTorusProRepFunctor Λ k (ULift.{u} (SymmetricIndex g)) ≅
      polarizedDeformationFunctor Λ k lam :=
  (formalTorusProRepNatIso Λ k (ULift.{u} (SymmetricIndex g))).trans
    (polarizedFormalTorusNatIso Λ k lam b).symm

end PolarizedProRep

end PrincipalPolarization

/-! ### Non-Degenerate Witness: Genus-2 Principally Polarized Abelian Surface -/

section GenusTwoWitness

/-- **Witness (Genus-2 Principally Polarized Ordinary Abelian Surface)**: for the standard
principally polarized ordinary Barsotti–Tate group of dimension $g = 2$ over $\mathbb{F}_p$
(base $\Lambda = W(\mathbb{F}_p)$), the unpolarized Serre–Tate formal torus has tangent dimension
$4$, the polarized symmetric formal subtorus has tangent dimension $3 = 2(2+1)/2$, there exists a
nontrivial polarized (symmetric) deformation over $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$,
and there exists an explicit asymmetric deformation outside the polarized subtorus. -/
private theorem exists_genusTwo_polarized_subtorus_witness (p : ℕ) [Fact p.Prime] :
    let := wittConstantCoeffAlgebra p (ZMod p)
    let G₀ := OrdinaryBTGroup.standard p 2 2
    let lam := PrincipalPolarization.standard p 2
    let A := ArtinLocalAlg.dualNumbers (WittVector p (ZMod p)) (ZMod p)
    Module.finrank (ZMod p)
        (TangentSpace (deformationFunctor (WittVector p (ZMod p)) (ZMod p) G₀)) = 4 ∧
      Module.finrank (ZMod p)
        (TangentSpace (polarizedDeformationFunctor (WittVector p (ZMod p)) (ZMod p) lam)) = 3 ∧
      (∃ G_sym : DeformationClass G₀ A,
        IsPolarizedDeformation lam G_sym ∧ G_sym ≠ canonicalLift G₀ A) ∧
      (∃ G_asym : DeformationClass G₀ A, ¬ IsPolarizedDeformation lam G_asym) := by
  dsimp only
  let := wittConstantCoeffAlgebra p (ZMod p)
  let G₀ := OrdinaryBTGroup.standard p 2 2
  let lam := PrincipalPolarization.standard p 2
  let A := ArtinLocalAlg.dualNumbers (WittVector p (ZMod p)) (ZMod p)
  let b : Module.Basis (Fin 2) ℤ_[p] G₀.EtaleTate := Pi.basisFun ℤ_[p] (Fin 2)
  let b₂ : Module.Basis (Fin 2) ℤ_[p] G₀.DualEtaleTate := Pi.basisFun ℤ_[p] (Fin 2)
  have hdim_unpol : Module.finrank (ZMod p)
      (TangentSpace (deformationFunctor (WittVector p (ZMod p)) (ZMod p) G₀)) = 4 := by
    rw [finrank_tangentSpace_deformationFunctor, OrdinaryBTGroup.standard_etaleRank,
      OrdinaryBTGroup.standard_multRank]
  have hdim_pol : Module.finrank (ZMod p)
      (TangentSpace (polarizedDeformationFunctor (WittVector p (ZMod p)) (ZMod p) lam)) = 3 := by
    rw [finrank_tangentSpace_polarizedDeformationFunctor lam b]
  let u : FormalGm A := ((FormalGmAdd.dualNumbersAddEquiv (WittVector p (ZMod p)) (ZMod p)).symm
    (1 : ZMod p)).toFormalGm
  have hu_ne : u ≠ 1 := by
    intro h
    have hval := congrArg (fun v : FormalGm A ↦ (v.1.1 : TrivSqZeroExt (ZMod p) (ZMod p)).snd) h
    rw [FormalGmAdd.dualNumbersAddEquiv_symm_val] at hval
    have hval' : ((1 : TrivSqZeroExt (ZMod p) (ZMod p)) + TrivSqZeroExt.inr 1).snd =
        (1 : TrivSqZeroExt (ZMod p) (ZMod p)).snd := hval
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add] at hval'
    exact one_ne_zero hval'
  let s01 : ULift.{0} (SymmetricIndex 2) := ⟨⟨0, 1, by decide⟩⟩
  let qSym : ULift.{0} (SymmetricIndex 2) → FormalGm A := fun s ↦
    if s.down.row ≠ s.down.col then u else 1
  let G_sym_pol : PolarizedDeformation lam A := (polarizedCoordEquiv lam b A).symm qSym
  have hG_sym_ne : G_sym_pol.1 ≠ canonicalLift G₀ A := by
    intro h
    have h01 : qPairing G_sym_pol.1 (b 0) (lam.toLinearEquiv (b 1)) = 1 := by
      rw [h, qPairing_canonicalLift]
    have hq01 : qPairing G_sym_pol.1 (b 0) (lam.toLinearEquiv (b 1)) = u := by
      have happ := congrFun ((polarizedCoordEquiv lam b A).apply_symm_apply qSym) s01
      rw [polarizedCoordEquiv_apply] at happ
      exact happ.trans (ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (by decide)))
    rw [hq01] at h01
    exact hu_ne h01
  let qAsym : Fin 2 × Fin 2 → FormalGm A := fun ij ↦ if ij = (0, 1) then u else 1
  let G_asym : DeformationClass G₀ A := (serreTateCoordEquiv b b₂ A).symm qAsym
  have hG_asym_not : ¬ IsPolarizedDeformation lam G_asym := by
    intro hpol
    have hsym := (isPolarizedDeformation_iff_qPairing_symm lam G_asym).mp hpol (b 0) (b 1)
    have h01 : qPairing G_asym (b 0) (b₂ 1) = u := by
      have happ := congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply qAsym) (0, 1)
      rw [serreTateCoordEquiv_apply] at happ
      exact happ.trans (ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl))
    have h10 : qPairing G_asym (b 1) (b₂ 0) = 1 := by
      have happ := congrFun ((serreTateCoordEquiv b b₂ A).apply_symm_apply qAsym) (1, 0)
      rw [serreTateCoordEquiv_apply] at happ
      exact happ.trans (ite_eq_right_iff.mpr fun heq ↦ False.elim ((by decide :
        ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 1)) heq))
    have h01' : qPairing G_asym (b 0) (b₂ 1) = qPairing G_asym (b 1) (b₂ 0) := hsym
    rw [h01, h10] at h01'
    exact hu_ne h01'
  exact ⟨hdim_unpol, hdim_pol, ⟨G_sym_pol.1, G_sym_pol.2, hG_sym_ne⟩, ⟨G_asym, hG_asym_not⟩⟩

end GenusTwoWitness

end PaperLib.SerreTate
