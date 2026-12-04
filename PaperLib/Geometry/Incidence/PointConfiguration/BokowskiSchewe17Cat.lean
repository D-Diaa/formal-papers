module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat00
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat01
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat02
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat03
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat04
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat05
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat06
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat07
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat08
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat09
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat10
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat11
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat12
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat13
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat14
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiSchewe17Cat15

/-!
# Full `(17_4)` Catalog `cat17` and Unconditional Safety

Combines the `16` catalog shards `cat17S00`..`cat17S15` (`1270` non-realizable `(17_4)`
configurations) into the lookup tree `cat17` and proves `CatSafe 17 cat17`.
-/

namespace PaperLib.PointConfiguration

public section

/-- Complete `1270`-entry catalog lookup tree for `(17_4)` configurations. -/
@[expose] def cat17 : CatTree :=
  .node
    (.node
      (.node (.node cat17S00 cat17S08) (.node cat17S04 cat17S12))
      (.node (.node cat17S02 cat17S10) (.node cat17S06 cat17S14)))
    (.node
      (.node (.node cat17S01 cat17S09) (.node cat17S05 cat17S13))
      (.node (.node cat17S03 cat17S11) (.node cat17S07 cat17S15)))

/-- Every primal and dual entry of `cat17` has no real geometric realization. -/
theorem cat17_safe : CatSafe 17 cat17 :=
  CatSafe.node
    (CatSafe.node
      (CatSafe.node (CatSafe.node cat17_safe_00 cat17_safe_08)
        (CatSafe.node cat17_safe_04 cat17_safe_12))
      (CatSafe.node (CatSafe.node cat17_safe_02 cat17_safe_10)
        (CatSafe.node cat17_safe_06 cat17_safe_14)))
    (CatSafe.node
      (CatSafe.node (CatSafe.node cat17_safe_01 cat17_safe_09)
        (CatSafe.node cat17_safe_05 cat17_safe_13))
      (CatSafe.node (CatSafe.node cat17_safe_03 cat17_safe_11)
        (CatSafe.node cat17_safe_07 cat17_safe_15)))

end

end PaperLib.PointConfiguration
