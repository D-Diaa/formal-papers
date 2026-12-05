module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 1

Pure-`Nat` kernel-verified sign-change certificate block 1 for `hardyZ` on
`[1274081/1024, 2249708/1024]`, yielding 849 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree1a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 1274081 16 20 false) (lf 1 1275146 16 20 true))
          (nd2 (lf 1 1276416 16 18 false) (lf 1 1277645 16 20 true))
          (nd2 (lf 1 1278648 16 20 false) (lf 1 1279939 16 18 true))
          (nd2 (lf 1 1281208 16 18 false) (lf 1 1282642 16 18 true)))
        (nd4
          (nd2 (lf 1 1284096 16 20 false) (lf 1 1285018 16 20 true))
          (nd2 (lf 1 1285960 16 22 false) (lf 1 1287107 16 18 true))
          (nd2 (lf 1 1288397 16 18 false) (lf 1 1289789 16 18 true))
          (nd2 (lf 1 1291182 16 18 false) (lf 1 1292349 16 20 true)))
        (nd4
          (nd2 (lf 1 1293455 16 20 false) (lf 1 1294664 16 18 true))
          (nd2 (lf 1 1295913 16 20 false) (lf 1 1297039 16 20 true))
          (nd2 (lf 2 1297818 16 22 false) (lf 1 1299436 16 16 true))
          (nd2 (lf 1 1301053 16 20 false) (lf 1 1302118 16 20 true)))
        (nd4
          (nd2 (lf 1 1303204 16 20 false) (lf 1 1304289 16 20 true))
          (nd2 (lf 1 1305272 16 20 false) (lf 1 1306644 16 18 true))
          (nd2 (lf 1 1307955 16 20 false) (lf 1 1309225 16 18 true))
          (nd2 (lf 1 1310454 16 20 false) (lf 1 1311703 16 18 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1313075 16 19 false) (lf 2 1313956 16 30 true))
          (nd2 (lf 1 1315021 16 19 false) (lf 1 1316147 16 19 true))
          (nd2 (lf 1 1317519 16 17 false) (lf 1 1319076 16 17 true))
          (nd2 (lf 1 1320468 16 21 false) (lf 2 1321226 16 30 true)))
        (nd4
          (nd2 (lf 1 1322312 16 19 false) (lf 1 1323684 16 19 true))
          (nd2 (lf 1 1324851 16 21 false) (lf 1 1325896 16 19 true))
          (nd2 (lf 1 1327227 16 19 false) (lf 1 1328620 16 19 true))
          (nd2 (lf 1 1329951 16 19 false) (lf 1 1331118 16 19 true)))
        (nd4
          (nd2 (lf 1 1332204 16 21 false) (lf 1 1333187 16 21 true))
          (nd2 (lf 1 1334149 16 19 false) (lf 1 1335685 16 17 true))
          (nd2 (lf 1 1337221 16 19 false) (lf 1 1338245 16 21 true))
          (nd2 (lf 1 1339474 16 19 false) (lf 1 1340621 16 25 true)))
        (nd4
          (nd2 (lf 1 1341747 16 19 false) (lf 1 1342976 16 21 true))
          (nd2 (lf 1 1344020 16 19 false) (lf 1 1345126 16 19 true))
          (nd2 (lf 1 1346662 16 17 false) (lf 1 1348178 16 21 true))
          (nd2 (lf 1 1349202 16 21 false) (lf 1 1350205 16 21 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1351168 16 21 false) (lf 1 1352499 16 19 true))
          (nd2 (lf 1 1353687 16 21 false) (lf 1 1355018 16 17 true))
          (nd2 (lf 1 1356472 16 19 false) (lf 1 1357435 16 21 true))
          (nd2 (lf 1 1358684 16 19 false) (lf 1 1360056 16 19 true)))
        (nd4
          (nd2 (lf 2 1360994 14 30 false) (lf 1 1361900 16 21 true))
          (nd2 (lf 1 1363169 16 19 false) (lf 1 1364685 16 17 true))
          (nd2 (lf 1 1366159 16 19 false) (lf 1 1367245 16 21 true))
          (nd2 (lf 1 1368269 16 21 false) (lf 1 1369313 16 21 true)))
        (nd4
          (nd2 (lf 1 1370481 16 19 false) (lf 1 1371812 16 19 true))
          (nd2 (lf 1 1372979 16 21 false) (lf 1 1374167 16 19 true))
          (nd2 (lf 1 1375580 16 19 false) (lf 1 1376932 16 19 true))
          (nd2 (lf 2 1377894 16 30 false) (lf 1 1379000 16 19 true)))
        (nd4
          (nd2 (lf 1 1380106 16 25 false) (lf 1 1381028 16 19 true))
          (nd2 (lf 1 1382605 16 17 false) (lf 1 1384141 16 19 true))
          (nd2 (lf 1 1385226 16 19 false) (lf 2 1386168 16 23 true))
          (nd2 (lf 1 1387377 16 19 false) (lf 1 1388667 16 21 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1389752 16 21 false) (lf 1 1390735 16 21 true))
          (nd2 (lf 1 1392128 16 19 false) (lf 1 1393541 16 19 true))
          (nd2 (lf 1 1394811 16 19 false) (lf 1 1396122 16 21 true))
          (nd2 (lf 1 1396982 16 23 false) (lf 1 1397862 16 21 true)))
        (nd4
          (nd2 (lf 1 1399173 16 19 false) (lf 1 1400545 16 19 true))
          (nd2 (lf 1 1401856 16 19 false) (lf 1 1403146 16 19 true))
          (nd2 (lf 1 1404232 16 21 false) (lf 1 1405399 16 19 true))
          (nd2 (lf 1 1406628 16 21 false) (lf 1 1407713 16 21 true)))
        (nd4
          (nd2 (lf 1 1408758 16 21 false) (lf 1 1409782 16 19 true))
          (nd2 (lf 1 1411400 16 17 false) (lf 1 1413018 16 25 true))
          (nd2 (lf 1 1413775 16 21 false) (lf 1 1414881 16 21 true))
          (nd2 (lf 1 1416008 16 21 false) (lf 1 1417134 16 19 true)))
        (nd4
          (nd2 (lf 1 1418342 16 19 false) (lf 1 1419715 16 19 true))
          (nd2 (lf 1 1420923 16 21 false) (lf 1 1422111 16 19 true))
          (nd2 (lf 1 1423442 16 19 false) (lf 1 1424609 16 21 true))
          (nd2 (lf 1 1425654 16 23 false) (lf 1 1426514 16 21 true)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 1427743 16 19 false) (lf 1 1429217 16 19 true))
          (nd2 (lf 1 1430651 16 19 false) (lf 1 1431839 16 21 true))
          (nd2 (lf 1 1432883 16 21 false) (lf 1 1433764 16 23 true))
          (nd2 (lf 1 1435116 16 19 false) (lf 1 1436426 16 27 true)))
        (nd4
          (nd2 (lf 1 1437266 16 21 false) (lf 1 1438618 16 19 true))
          (nd2 (lf 1 1440072 16 19 false) (lf 1 1441341 16 21 true))
          (nd2 (lf 1 1442488 16 21 false) (lf 1 1443512 16 23 true))
          (nd2 (lf 1 1444536 16 21 false) (lf 1 1445519 16 21 true)))
        (nd4
          (nd2 (lf 1 1446932 16 19 false) (lf 1 1448468 16 19 true))
          (nd2 (lf 2 1449631 16 31 false) (lf 1 1450557 16 21 true))
          (nd2 (lf 1 1451889 16 19 false) (lf 1 1453097 16 21 true))
          (nd2 (lf 1 1454039 16 21 false) (lf 1 1455247 16 19 true)))
        (nd4
          (nd2 (lf 1 1456312 16 21 false) (lf 1 1457705 16 19 true))
          (nd2 (lf 1 1459241 16 19 false) (lf 1 1460449 16 23 true))
          (nd2 (lf 1 1461268 16 23 false) (lf 1 1462313 16 21 true))
          (nd2 (lf 1 1463460 16 21 false) (lf 1 1464771 16 19 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1465999 16 21 false) (lf 1 1467290 16 19 true))
          (nd2 (lf 1 1468600 16 21 false) (lf 1 1469604 16 21 true))
          (nd2 (lf 1 1470874 16 19 false) (lf 1 1472082 16 23 true))
          (nd2 (lf 1 1473004 16 21 false) (lf 1 1473884 16 23 true)))
        (nd4
          (nd2 (lf 1 1475441 16 19 false) (lf 1 1476997 16 21 true))
          (nd2 (lf 1 1478083 16 21 false) (lf 1 1479188 16 21 true))
          (nd2 (lf 1 1480151 16 23 false) (lf 1 1481298 16 21 true))
          (nd2 (lf 1 1482527 16 21 false) (lf 1 1483694 16 21 true)))
        (nd4
          (nd2 (lf 1 1484943 16 19 false) (lf 1 1486152 16 19 true))
          (nd2 (lf 1 1487524 16 19 false) (lf 1 1488855 16 25 true))
          (nd2 (lf 1 1489715 16 21 false) (lf 1 1490698 16 21 true))
          (nd2 (lf 1 1491866 16 21 false) (lf 1 1492992 16 21 true)))
        (nd4
          (nd2 (lf 1 1494487 16 18 false) (lf 1 1496003 16 22 true))
          (nd2 (lf 1 1496863 16 22 false) (lf 1 1497907 16 22 true))
          (nd2 (lf 1 1499136 16 20 false) (lf 1 1500406 16 20 true))
          (nd2 (lf 1 1501389 16 22 false) (lf 1 1502413 16 20 true))))
      (nd3
        (nd4
          (nd2 (lf 1 1503805 16 18 false) (lf 1 1505280 16 20 true))
          (nd2 (lf 1 1506488 16 24 false) (lf 1 1507533 16 20 true))
          (nd2 (lf 1 1508700 16 24 false) (lf 2 1509376 16 24 true))
          (nd2 (lf 1 1510728 16 20 false) (lf 1 1512161 16 20 true)))
        (nd4
          (nd2 (lf 1 1513390 16 20 false) (lf 1 1514578 16 20 true))
          (nd2 (lf 1 1515766 16 20 false) (lf 1 1516913 16 20 true))
          (nd2 (lf 1 1518060 16 22 false) (lf 1 1519165 16 22 true))
          (nd2 (lf 1 1520128 16 22 false) (lf 1 1521275 16 20 true)))
        (nd2
          (nd2 (lf 1 1522790 16 18 false) (lf 1 1524306 16 20 true))
          (nd2 (lf 1 1525330 16 24 false) (lf 1 1526129 16 24 true)))))

private theorem certTree1a_ok :
    checkCertTree certTree1a = some (1274081, false, 1526129, true, 211) := by
  decide

private def certTree1b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 1527296 16 20 false) (lf 1 1528566 16 20 true))
          (nd2 (lf 1 1529610 16 22 false) (lf 1 1530900 16 20 true))
          (nd2 (lf 1 1532273 16 20 false) (lf 1 1533358 16 22 true))
          (nd2 (lf 1 1534607 16 20 false) (lf 1 1535959 16 22 true)))
        (nd4
          (nd2 (lf 1 1536778 16 24 false) (lf 1 1537823 16 22 true))
          (nd2 (lf 1 1538826 16 22 false) (lf 1 1540321 16 18 true))
          (nd2 (lf 1 1541796 16 20 false) (lf 1 1542902 16 20 true))
          (nd2 (lf 1 1544008 16 22 false) (lf 1 1544991 16 22 true)))
        (nd4
          (nd2 (lf 1 1546117 16 20 false) (lf 1 1547387 16 20 true))
          (nd2 (lf 1 1548534 16 22 false) (lf 1 1549476 16 20 true))
          (nd2 (lf 1 1550971 16 18 false) (lf 1 1552425 16 22 true))
          (nd2 (lf 1 1553449 16 20 false) (lf 1 1554493 16 24 true)))
        (nd4
          (nd2 (lf 1 1555538 16 22 false) (lf 1 1556500 16 24 true))
          (nd2 (lf 1 1557729 16 20 false) (lf 1 1559204 16 20 true))
          (nd2 (lf 1 1560576 16 20 false) (lf 1 1561580 16 24 true))
          (nd2 (lf 1 1562583 16 20 false) (lf 1 1563894 16 20 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1565143 16 22 false) (lf 2 1565901 16 24 true))
          (nd2 (lf 1 1567089 16 20 false) (lf 1 1568399 16 20 true))
          (nd2 (lf 1 1569792 16 20 false) (lf 1 1571185 16 20 true))
          (nd2 (lf 1 1572229 16 24 false) (lf 1 1573089 16 22 true)))
        (nd4
          (nd2 (lf 1 1574093 16 22 false) (lf 1 1575424 16 20 true))
          (nd2 (lf 1 1576632 16 22 false) (lf 1 1577861 16 20 true))
          (nd2 (lf 1 1579131 16 22 false) (lf 1 1580319 16 20 true))
          (nd2 (lf 1 1581527 16 22 false) (lf 1 1582572 16 22 true)))
        (nd4
          (nd2 (lf 1 1583759 16 22 false) (lf 1 1584701 16 26 true))
          (nd2 (lf 1 1585623 16 22 false) (lf 1 1587220 16 18 true))
          (nd2 (lf 1 1588818 16 22 false) (lf 1 1589637 16 22 true))
          (nd2 (lf 1 1590743 16 20 false) (lf 1 1591849 16 22 true)))
        (nd4
          (nd2 (lf 1 1592914 16 20 false) (lf 1 1594143 16 20 true))
          (nd2 (lf 1 1595269 16 22 false) (lf 1 1596498 16 20 true))
          (nd2 (lf 1 1597768 16 20 false) (lf 1 1599058 16 20 true))
          (nd2 (lf 1 1600348 16 22 false) (lf 1 1601290 16 24 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1602130 16 24 false) (lf 1 1603277 16 20 true))
          (nd2 (lf 1 1604588 16 20 false) (lf 1 1605939 16 20 true))
          (nd2 (lf 1 1607311 16 20 false) (lf 1 1608458 16 24 true))
          (nd2 (lf 1 1609216 16 22 false) (lf 1 1610547 16 20 true)))
        (nd4
          (nd2 (lf 1 1611796 16 26 false) (lf 1 1612759 16 22 true))
          (nd2 (lf 1 1613742 16 24 false) (lf 1 1615114 16 20 true))
          (nd2 (lf 1 1616609 16 20 false) (lf 1 1617818 16 22 true))
          (nd2 (lf 1 1618801 16 22 false) (lf 1 1619825 16 22 true)))
        (nd4
          (nd2 (lf 1 1620869 16 22 false) (lf 1 1621873 16 22 true))
          (nd2 (lf 1 1623306 16 20 false) (lf 1 1624699 16 22 true))
          (nd2 (lf 1 1625702 16 22 false) (lf 1 1626890 16 20 true))
          (nd2 (lf 1 1628160 16 20 false) (lf 1 1629245 16 26 true)))
        (nd4
          (nd2 (lf 1 1630228 16 22 false) (lf 1 1631355 16 22 true))
          (nd2 (lf 1 1632317 16 22 false) (lf 1 1633792 16 20 true))
          (nd2 (lf 1 1635308 16 20 false) (lf 1 1636393 16 24 true))
          (nd2 (lf 1 1637356 16 22 false) (lf 1 1638236 16 28 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1639506 16 20 false) (lf 1 1640796 16 22 true))
          (nd2 (lf 1 1641759 16 22 false) (lf 1 1643110 16 20 true))
          (nd2 (lf 1 1644421 16 22 false) (lf 1 1645507 16 20 true))
          (nd2 (lf 1 1646756 16 22 false) (lf 1 1647923 16 22 true)))
        (nd4
          (nd2 (lf 2 1648763 16 33 false) (lf 1 1649664 16 22 true))
          (nd2 (lf 1 1651057 16 20 false) (lf 1 1652531 16 20 true))
          (nd2 (lf 1 1653862 16 22 false) (lf 1 1654784 16 22 true))
          (nd2 (lf 1 1655890 16 22 false) (lf 1 1656975 16 22 true)))
        (nd4
          (nd2 (lf 1 1658122 16 22 false) (lf 1 1659249 16 22 true))
          (nd2 (lf 1 1660375 16 20 false) (lf 1 1661501 16 22 true))
          (nd2 (lf 1 1662915 16 20 false) (lf 1 1664410 16 22 true))
          (nd2 (lf 2 1665229 16 25 false) (lf 1 1666212 16 22 true)))
        (nd4
          (nd2 (lf 1 1667318 16 22 false) (lf 1 1668342 16 22 true))
          (nd2 (lf 1 1669632 16 20 false) (lf 1 1671066 16 20 true))
          (nd2 (lf 1 1672315 16 22 false) (lf 1 1673257 16 22 true))
          (nd2 (lf 1 1674383 16 22 false) (lf 1 1675633 16 22 true)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 1676800 16 22 false) (lf 1 1677640 16 24 true))
          (nd2 (lf 1 1678684 16 22 false) (lf 1 1680179 16 20 true))
          (nd2 (lf 1 1681592 16 24 false) (lf 1 1682678 16 20 true))
          (nd2 (lf 1 1683886 16 26 false) (lf 1 1684664 16 24 true)))
        (nd4
          (nd2 (lf 1 1685688 16 22 false) (lf 1 1686999 16 21 true))
          (nd2 (lf 1 1688248 16 21 false) (lf 1 1689395 16 21 true))
          (nd2 (lf 1 1690665 16 21 false) (lf 1 1691853 16 21 true))
          (nd2 (lf 1 1693041 16 21 false) (lf 1 1694167 16 25 true)))
        (nd4
          (nd2 (lf 1 1695068 16 23 false) (lf 1 1696215 16 21 true))
          (nd2 (lf 1 1697137 16 25 false) (lf 1 1698652 16 19 true))
          (nd2 (lf 1 1700229 16 23 false) (lf 1 1701171 16 23 true))
          (nd2 (lf 1 1702011 16 25 false) (lf 1 1703199 16 21 true)))
        (nd4
          (nd2 (lf 1 1704448 16 23 false) (lf 1 1705431 16 23 true))
          (nd2 (lf 1 1706598 16 21 false) (lf 1 1707848 16 21 true))
          (nd2 (lf 1 1709076 16 21 false) (lf 1 1710387 16 21 true))
          (nd2 (lf 1 1711596 16 23 false) (lf 1 1712579 16 23 true))))
      (nd4
        (nd4
          (nd2 (lf 1 1713500 16 25 false) (lf 1 1714422 16 23 true))
          (nd2 (lf 1 1715794 16 21 false) (lf 1 1717228 16 21 true))
          (nd2 (lf 1 1718415 16 21 false) (lf 1 1719562 16 21 true))
          (nd2 (lf 1 1720607 16 27 false) (lf 1 1721590 16 21 true)))
        (nd4
          (nd2 (lf 1 1722880 16 21 false) (lf 1 1724068 16 23 true))
          (nd2 (lf 1 1724805 16 29 false) (lf 1 1726136 16 21 true))
          (nd2 (lf 1 1727631 16 21 false) (lf 1 1728963 16 23 true))
          (nd2 (lf 1 1729864 16 23 false) (lf 1 1730929 16 23 true)))
        (nd4
          (nd2 (lf 1 1731891 16 27 false) (lf 1 1732997 16 21 true))
          (nd2 (lf 1 1734205 16 21 false) (lf 1 1735557 16 21 true))
          (nd2 (lf 1 1736909 16 23 false) (lf 1 1737748 16 23 true))
          (nd2 (lf 1 1739018 16 21 false) (lf 1 1740349 16 23 true)))
        (nd4
          (nd2 (lf 1 1741210 16 23 false) (lf 1 1742193 16 23 true))
          (nd2 (lf 1 1743299 16 21 false) (lf 1 1744548 16 21 true))
          (nd2 (lf 1 1746022 16 21 false) (lf 1 1747374 16 31 true))
          (nd2 (lf 1 1748255 16 23 false) (lf 1 1749217 16 25 true))))
      (nd3
        (nd4
          (nd2 (lf 1 1750262 16 21 false) (lf 1 1751511 16 21 true))
          (nd2 (lf 1 1752719 16 23 false) (lf 1 1753743 16 23 true))
          (nd2 (lf 1 1755034 16 21 false) (lf 1 1756385 16 21 true))
          (nd2 (lf 1 1757471 16 23 false) (lf 1 1758577 16 23 true)))
        (nd4
          (nd2 (lf 1 1759683 16 23 false) (lf 1 1760604 16 25 true))
          (nd2 (lf 1 1761464 16 23 false) (lf 1 1763021 16 19 true))
          (nd2 (lf 1 1764516 16 23 false) (lf 1 1765499 16 23 true))
          (nd2 (lf 1 1766584 16 23 false) (lf 1 1767567 16 23 true)))
        (nd3
          (nd2 (lf 1 1768796 16 21 false) (lf 1 1769882 16 25 true))
          (nd2 (lf 1 1770926 16 21 false) (lf 1 1772073 16 23 true))
          (lf 1 1773322 16 21 false))))

private theorem certTree1b_ok :
    checkCertTree certTree1b = some (1527296, false, 1773322, false, 212) := by
  decide

private def certTree1c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 1774674 16 21 true) (lf 1 1775985 16 23 false))
          (nd2 (lf 2 1777029 16 26 true) (lf 1 1777684 16 25 false))
          (nd2 (lf 1 1778893 16 21 true) (lf 1 1780081 16 23 false))
          (nd2 (lf 1 1781268 16 21 true) (lf 1 1782661 16 21 false)))
        (nd4
          (nd2 (lf 1 1783910 16 23 true) (lf 1 1784812 16 23 false))
          (nd2 (lf 1 1785958 16 21 true) (lf 1 1787208 16 23 false))
          (nd2 (lf 1 1788252 16 27 true) (lf 1 1789174 16 23 false))
          (nd2 (lf 1 1790177 16 23 true) (lf 1 1791672 16 19 false)))
        (nd4
          (nd2 (lf 1 1793188 16 23 true) (lf 1 1794109 16 23 false))
          (nd2 (lf 1 1795154 16 23 true) (lf 1 1796260 16 23 false))
          (nd2 (lf 1 1797100 16 29 true) (lf 1 1798369 16 21 false))
          (nd2 (lf 1 1799680 16 23 true) (lf 1 1800827 16 21 false)))
        (nd4
          (nd2 (lf 1 1801974 16 23 true) (lf 1 1803223 16 21 false))
          (nd2 (lf 1 1804452 16 25 true) (lf 1 1805414 16 23 false))
          (nd2 (lf 1 1806479 16 23 true) (lf 1 1807401 16 23 false))
          (nd2 (lf 1 1808527 16 21 true) (lf 1 1809920 16 21 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1811374 16 21 true) (lf 2 1812562 16 35 false))
          (nd2 (lf 1 1813299 16 25 true) (lf 1 1814344 16 23 false))
          (nd2 (lf 1 1815634 16 21 true) (lf 1 1816822 16 23 false))
          (nd2 (lf 1 1817641 16 25 true) (lf 1 1818993 16 21 false)))
        (nd4
          (nd2 (lf 1 1820303 16 23 true) (lf 1 1821471 16 21 false))
          (nd2 (lf 1 1822761 16 23 true) (lf 1 1823744 16 25 false))
          (nd2 (lf 1 1824666 16 23 true) (lf 1 1825567 16 25 false))
          (nd2 (lf 1 1826796 16 21 true) (lf 1 1828250 16 21 false)))
        (nd4
          (nd2 (lf 1 1829560 16 23 true) (lf 1 1830543 16 23 false))
          (nd2 (lf 1 1831649 16 23 true) (lf 1 1832776 16 23 false))
          (nd2 (lf 1 1833841 16 23 true) (lf 1 1834947 16 23 false))
          (nd2 (lf 1 1836093 16 23 true) (lf 1 1836933 16 23 false)))
        (nd4
          (nd2 (lf 1 1838428 16 21 true) (lf 1 1839964 16 23 false))
          (nd2 (lf 1 1840886 16 25 true) (lf 1 1841869 16 23 false))
          (nd2 (lf 1 1842831 16 25 true) (lf 1 1843937 16 23 false))
          (nd2 (lf 1 1845084 16 23 true) (lf 1 1846333 16 21 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1847624 16 23 true) (lf 1 1848832 16 23 false))
          (nd2 (lf 2 1849795 16 27 true) (lf 1 1851003 16 21 false))
          (nd2 (lf 1 1852314 14 31 true) (lf 1 1853092 16 25 false))
          (nd2 (lf 1 1853993 16 25 true) (lf 1 1855242 16 21 false)))
        (nd4
          (nd2 (lf 1 1856696 16 21 true) (lf 1 1858007 16 23 false))
          (nd2 (lf 1 1859113 16 23 true) (lf 1 1860137 14 31 false))
          (nd2 (lf 1 1860936 16 25 true) (lf 1 1862164 16 21 false))
          (nd2 (lf 1 1863393 16 23 true) (lf 1 1864458 16 23 false)))
        (nd4
          (nd2 (lf 1 1865626 16 23 true) (lf 1 1866854 16 21 false))
          (nd2 (lf 1 1868186 16 21 true) (lf 1 1869353 16 25 false))
          (nd2 (lf 1 1870213 16 25 true) (lf 1 1871319 16 23 false))
          (nd2 (lf 1 1872302 16 29 true) (lf 1 1873265 16 23 false)))
        (nd4
          (nd2 (lf 1 1874801 16 21 true) (lf 1 1876316 16 23 false))
          (nd2 (lf 2 1877115 16 27 true) (lf 1 1878118 16 23 false))
          (nd2 (lf 1 1879327 16 23 true) (lf 1 1880433 16 23 false))
          (nd2 (lf 1 1881539 16 23 true) (lf 1 1882501 16 25 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1883668 16 21 true) (lf 1 1885000 16 21 false))
          (nd2 (lf 1 1886310 16 21 true) (lf 1 1887519 16 23 false))
          (nd2 (lf 1 1888502 16 25 true) (lf 1 1889382 16 27 false))
          (nd2 (lf 1 1890263 16 23 true) (lf 1 1891676 16 22 false)))
        (nd4
          (nd2 (lf 1 1892884 16 26 true) (lf 1 1894072 16 22 false))
          (nd2 (lf 1 1895383 16 24 true) (lf 1 1896325 16 24 false))
          (nd2 (lf 1 1897431 16 22 true) (lf 1 1898639 16 22 false))
          (nd2 (lf 1 1899725 16 24 true) (lf 1 1900564 16 24 false)))
        (nd4
          (nd2 (lf 1 1901609 16 22 true) (lf 1 1903084 16 20 false))
          (nd2 (lf 1 1904579 16 22 true) (lf 1 1905582 16 24 false))
          (nd2 (lf 1 1906442 16 26 true) (lf 1 1907507 16 24 false))
          (nd2 (lf 1 1908634 16 24 true) (lf 1 1909658 16 24 false)))
        (nd4
          (nd2 (lf 1 1910907 16 22 true) (lf 1 1912218 16 22 false))
          (nd2 (lf 1 1913242 16 24 true) (lf 1 1914450 16 22 false))
          (nd2 (lf 1 1915761 16 24 true) (lf 1 1916785 16 24 false))
          (nd2 (lf 1 1917604 16 30 true) (lf 1 1918710 16 22 false)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 1919713 16 26 true) (lf 1 1921106 16 20 false))
          (nd2 (lf 1 1922560 16 22 true) (lf 1 1923625 16 24 false))
          (nd2 (lf 1 1924690 16 24 true) (lf 1 1925489 16 26 false))
          (nd2 (lf 1 1926697 16 22 true) (lf 1 1927987 16 24 false)))
        (nd4
          (nd2 (lf 1 1928929 16 26 true) (lf 1 1929933 16 22 false))
          (nd2 (lf 1 1931346 16 22 true) (lf 1 1932698 16 24 false))
          (nd2 (lf 1 1933701 16 24 true) (lf 1 1934868 16 24 false))
          (nd2 (lf 2 1935852 16 36 true) (lf 1 1936650 16 24 false)))
        (nd4
          (nd2 (lf 1 1937777 16 22 true) (lf 1 1939169 16 22 false))
          (nd2 (lf 1 1940541 16 22 true) (lf 1 1941627 16 24 false))
          (nd2 (lf 1 1942589 16 24 true) (lf 1 1943736 16 22 false))
          (nd2 (lf 1 1944945 16 24 true) (lf 1 1945907 16 26 false)))
        (nd4
          (nd2 (lf 1 1946931 16 24 true) (lf 1 1948037 16 24 false))
          (nd2 (lf 1 1949204 16 22 true) (lf 1 1950638 16 22 false))
          (nd2 (lf 1 1952072 16 28 true) (lf 1 1952748 16 26 false))
          (nd2 (lf 1 1953731 16 24 true) (lf 1 1954796 16 24 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1955963 16 22 true) (lf 1 1957110 16 24 false))
          (nd2 (lf 1 1958339 16 22 true) (lf 1 1959629 16 22 false))
          (nd2 (lf 1 1960653 16 24 true) (lf 1 1961800 16 22 false))
          (nd2 (lf 1 1962967 16 24 true) (lf 1 1964032 16 24 false)))
        (nd4
          (nd2 (lf 1 1965056 14 32 true) (lf 1 1965711 16 26 false))
          (nd2 (lf 1 1967247 16 20 true) (lf 1 1968742 16 22 false))
          (nd2 (lf 1 1969807 16 24 true) (lf 1 1970831 16 24 false))
          (nd2 (lf 1 1971896 16 24 true) (lf 1 1972777 16 26 false)))
        (nd4
          (nd2 (lf 1 1973965 16 22 true) (lf 1 1975214 16 24 false))
          (nd2 (lf 1 1976218 16 24 true) (lf 1 1977405 16 22 false))
          (nd2 (lf 1 1978675 16 22 true) (lf 1 1979924 16 22 false))
          (nd2 (lf 1 1981071 16 28 true) (lf 1 1981911 16 24 false)))
        (nd4
          (nd2 (lf 1 1982894 16 24 true) (lf 1 1983959 16 24 false))
          (nd2 (lf 1 1985085 16 22 true) (lf 1 1986519 16 22 false))
          (nd2 (lf 1 1987932 16 24 true) (lf 1 1988833 16 26 false))
          (nd2 (lf 1 1989673 16 26 true) (lf 1 1990922 16 22 false))))
      (nd3
        (nd4
          (nd2 (lf 1 1992192 16 26 true) (lf 1 1992991 16 26 false))
          (nd2 (lf 1 1994076 16 22 true) (lf 1 1995284 16 22 false))
          (nd2 (lf 1 1996636 16 22 true) (lf 1 1997926 16 24 false))
          (nd2 (lf 1 1998971 16 24 true) (lf 1 2000015 16 26 false)))
        (nd4
          (nd2 (lf 1 2000876 16 24 true) (lf 1 2001838 16 24 false))
          (nd2 (lf 1 2003108 16 22 true) (lf 1 2004480 16 22 false))
          (nd2 (lf 1 2005586 16 26 true) (lf 1 2006692 16 22 false))
          (nd2 (lf 1 2007921 16 24 true) (lf 1 2008883 16 24 false)))
        (nd2
          (nd2 (lf 1 2010010 16 24 true) (lf 1 2011116 16 26 false))
          (nd2 (lf 1 2012058 16 24 true) (lf 1 2012979 16 24 false)))))

private theorem certTree1c_ok :
    checkCertTree certTree1c = some (1774674, true, 2012979, false, 211) := by
  decide

private def certTree1d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 2014474 16 20 true) (lf 1 2015990 16 26 false))
          (nd2 (lf 1 2016911 16 24 true) (lf 1 2017874 16 28 false))
          (nd2 (lf 1 2018796 16 24 true) (lf 1 2019942 16 24 false))
          (nd2 (lf 1 2021130 16 24 true) (lf 1 2022134 16 24 false)))
        (nd4
          (nd2 (lf 1 2023444 16 22 true) (lf 2 2024648 14 46 false))
          (nd2 (lf 1 2025656 16 22 true) (lf 1 2026967 16 22 false))
          (nd2 (lf 1 2028155 16 28 true) (lf 1 2028913 16 26 false))
          (nd2 (lf 1 2029834 16 24 true) (lf 1 2030981 16 22 false)))
        (nd4
          (nd2 (lf 1 2032312 16 22 true) (lf 1 2033684 16 22 false))
          (nd2 (lf 1 2034893 16 24 true) (lf 1 2035773 16 32 false))
          (nd2 (lf 1 2036777 16 24 true) (lf 1 2037862 16 24 false))
          (nd2 (lf 1 2039030 16 22 true) (lf 1 2040197 16 24 false)))
        (nd4
          (nd2 (lf 1 2041057 16 24 true) (lf 1 2042327 16 22 false))
          (nd2 (lf 1 2043740 16 22 true) (lf 1 2044989 16 26 false))
          (nd2 (lf 1 2045809 16 26 true) (lf 1 2046894 16 24 false))
          (nd2 (lf 1 2047959 16 26 true) (lf 1 2048717 16 28 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2050109 16 22 true) (lf 1 2051523 16 22 false))
          (nd2 (lf 1 2052669 16 24 true) (lf 1 2053632 16 24 false))
          (nd2 (lf 1 2054697 16 24 true) (lf 1 2055905 16 24 false))
          (nd2 (lf 1 2056991 16 26 true) (lf 1 2057912 16 24 false)))
        (nd4
          (nd2 (lf 1 2058895 16 24 true) (lf 1 2060145 16 22 false))
          (nd2 (lf 1 2061496 16 22 true) (lf 1 2062787 16 24 false))
          (nd2 (lf 1 2063933 16 26 true) (lf 1 2064794 16 26 false))
          (nd2 (lf 1 2065531 16 28 true) (lf 1 2066842 16 22 false)))
        (nd4
          (nd2 (lf 1 2068050 16 26 true) (lf 1 2069094 16 22 false))
          (nd2 (lf 1 2070364 16 22 true) (lf 1 2071572 16 24 false))
          (nd2 (lf 1 2072617 16 24 true) (lf 1 2073764 16 24 false))
          (nd2 (lf 1 2074911 16 26 true) (lf 1 2075812 16 26 false)))
        (nd4
          (nd2 (lf 1 2076774 16 24 true) (lf 1 2077737 16 24 false))
          (nd2 (lf 1 2079252 16 22 true) (lf 1 2080788 16 26 false))
          (nd2 (lf 1 2081526 16 26 true) (lf 1 2082591 16 24 false))
          (nd2 (lf 1 2083656 16 28 true) (lf 1 2084700 16 24 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2085765 16 26 true) (lf 1 2086953 16 22 false))
          (nd2 (lf 1 2088079 16 26 true) (lf 1 2089185 16 22 false))
          (nd2 (lf 1 2090516 16 22 true) (lf 1 2091766 16 24 false))
          (nd2 (lf 1 2092708 16 26 true) (lf 1 2093650 16 26 false)))
        (nd4
          (nd2 (lf 1 2094551 16 26 true) (lf 1 2095657 16 24 false))
          (nd2 (lf 1 2096947 16 22 true) (lf 1 2098278 16 22 false))
          (nd2 (lf 1 2099507 16 24 true) (lf 1 2100511 16 26 false))
          (nd2 (lf 1 2101350 16 26 true) (lf 1 2102559 16 22 false)))
        (nd4
          (nd2 (lf 1 2103828 16 24 true) (lf 1 2104709 16 30 false))
          (nd2 (lf 1 2105569 16 24 true) (lf 1 2106962 16 21 false))
          (nd2 (lf 1 2108334 16 23 true) (lf 1 2109501 16 23 false))
          (nd2 (lf 1 2110566 16 29 true) (lf 1 2111468 16 25 false)))
        (nd4
          (nd2 (lf 1 2112451 16 27 true) (lf 1 2113393 16 25 false))
          (nd2 (lf 1 2114683 16 23 true) (lf 1 2115973 16 23 false))
          (nd2 (lf 1 2117181 16 23 true) (lf 1 2118144 16 31 false))
          (nd2 (lf 1 2119311 16 23 true) (lf 1 2120581 16 25 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2121421 16 27 true) (lf 1 2122486 16 23 false))
          (nd2 (lf 1 2123551 16 25 true) (lf 1 2124452 16 25 false))
          (nd2 (lf 1 2125906 16 21 true) (lf 1 2127401 16 25 false))
          (nd2 (lf 1 2128384 16 27 true) (lf 1 2129183 16 27 false)))
        (nd4
          (nd2 (lf 1 2130227 16 25 true) (lf 1 2131333 16 25 false))
          (nd2 (lf 1 2132500 16 23 true) (lf 1 2133545 16 27 false))
          (nd2 (lf 1 2134692 16 23 true) (lf 1 2136003 16 23 false))
          (nd2 (lf 1 2137108 16 25 true) (lf 1 2138194 16 23 false)))
        (nd4
          (nd2 (lf 1 2139402 16 25 true) (lf 2 2140406 16 29 false))
          (nd2 (lf 1 2141082 16 27 true) (lf 1 2142188 16 23 false))
          (nd2 (lf 1 2143621 16 21 true) (lf 1 2144973 16 25 false))
          (nd2 (lf 1 2146017 16 25 true) (lf 1 2147123 16 25 false)))
        (nd4
          (nd2 (lf 1 2148024 16 27 true) (lf 1 2149069 16 23 false))
          (nd2 (lf 1 2150298 16 25 true) (lf 1 2151281 16 27 false))
          (nd2 (lf 1 2152346 16 23 true) (lf 1 2153452 16 25 false))
          (nd2 (lf 1 2154803 16 23 true) (lf 1 2156196 16 27 false)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 2157097 16 25 true) (lf 1 2157978 16 31 false))
          (nd2 (lf 1 2158961 16 25 true) (lf 1 2160087 16 25 false))
          (nd2 (lf 1 2161091 16 25 true) (lf 1 2162483 16 21 false))
          (nd2 (lf 1 2163876 16 27 true) (lf 1 2164695 16 25 false)))
        (nd4
          (nd2 (lf 1 2165740 16 25 true) (lf 1 2166948 16 23 false))
          (nd2 (lf 1 2168095 16 25 true) (lf 1 2169016 16 25 false))
          (nd2 (lf 1 2169938 16 25 true) (lf 1 2171044 16 23 false))
          (nd2 (lf 1 2172457 16 23 true) (lf 1 2173809 16 25 false)))
        (nd4
          (nd2 (lf 1 2174812 16 25 true) (lf 1 2175877 16 25 false))
          (nd2 (lf 1 2176758 16 31 true) (lf 1 2177597 16 25 false))
          (nd2 (lf 1 2178949 16 23 true) (lf 1 2180157 16 25 false))
          (nd2 (lf 1 2181161 16 23 true) (lf 1 2182431 16 23 false)))
        (nd4
          (nd2 (lf 1 2183598 16 25 true) (lf 1 2184663 16 25 false))
          (nd2 (lf 1 2185769 16 25 true) (lf 1 2186772 16 25 false))
          (nd2 (lf 1 2187776 16 27 true) (lf 1 2188554 16 27 false))
          (nd2 (lf 1 2189926 16 23 true) (lf 1 2191401 16 23 false))))
      (nd4
        (nd4
          (nd2 (lf 1 2192671 16 27 true) (lf 1 2193449 16 27 false))
          (nd2 (lf 1 2194350 16 25 true) (lf 1 2195579 16 23 false))
          (nd2 (lf 1 2196685 16 27 true) (lf 1 2197627 16 25 false))
          (nd2 (lf 1 2198774 16 23 true) (lf 1 2200003 16 23 false)))
        (nd4
          (nd2 (lf 1 2201129 16 25 true) (lf 1 2202358 16 23 false))
          (nd2 (lf 1 2203689 16 27 true) (lf 1 2204385 16 29 false))
          (nd2 (lf 1 2205368 16 25 true) (lf 1 2206331 16 27 false))
          (nd2 (lf 1 2207498 16 23 true) (lf 1 2208870 16 23 false)))
        (nd4
          (nd2 (lf 1 2210120 16 25 true) (lf 1 2211185 16 25 false))
          (nd2 (lf 1 2212209 16 25 true) (lf 1 2213171 16 25 false))
          (nd2 (lf 1 2214318 16 25 true) (lf 1 2215485 16 25 false))
          (nd2 (lf 1 2216468 16 25 true) (lf 1 2217247 16 27 false)))
        (nd4
          (nd2 (lf 1 2218701 16 23 true) (lf 1 2220196 16 25 false))
          (nd2 (lf 1 2221138 16 31 true) (lf 1 2222121 16 25 false))
          (nd2 (lf 1 2223186 16 27 true) (lf 1 2224005 16 27 false))
          (nd2 (lf 1 2225111 16 25 true) (lf 1 2226340 16 23 false))))
      (nd3
        (nd4
          (nd2 (lf 1 2227630 16 23 true) (lf 1 2228797 16 25 false))
          (nd2 (lf 1 2229760 16 25 true) (lf 1 2230907 16 25 false))
          (nd2 (lf 1 2232115 16 25 true) (lf 1 2233180 16 27 false))
          (nd2 (lf 1 2233856 16 29 true) (lf 1 2235023 16 23 false)))
        (nd4
          (nd2 (lf 1 2236150 16 25 true) (lf 1 2237481 16 23 false))
          (nd2 (lf 1 2238894 16 25 true) (lf 1 2239898 16 27 false))
          (nd2 (lf 1 2240717 16 27 true) (lf 1 2241618 16 25 false))
          (nd2 (lf 1 2242867 16 23 true) (lf 1 2244014 16 27 false)))
        (nd3
          (nd2 (lf 1 2244977 16 25 true) (lf 1 2246185 16 23 false))
          (nd2 (lf 1 2247393 16 25 true) (lf 1 2248602 16 23 false))
          (lf 1 2249708 16 27 true))))

private theorem certTree1d_ok :
    checkCertTree certTree1d = some (2014474, true, 2249708, true, 212) := by
  decide

/-- Block 1 yields 849 distinct critical-line zeros of `hardyZ` strictly inside
`(1274081 / 1024, 2249708 / 1024)`. -/
theorem zetaCert1_zeros :
    1274081 ≤ 2249708 ∧
      (if false then 0 < hardyZ (((1274081 : ℕ) : ℝ) / 1024)
        else hardyZ (((1274081 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((2249708 : ℕ) : ℝ) / 1024)
        else hardyZ (((2249708 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 849 ∧
        ∀ t ∈ Z, ((1274081 : ℕ) : ℝ) / 1024 < t ∧
          t < ((2249708 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree1a certTree1a_ok
  have hb := certTree_zeros certTree1b certTree1b_ok
  have hc := certTree_zeros certTree1c certTree1c_ok
  have hd := certTree_zeros certTree1d certTree1d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
