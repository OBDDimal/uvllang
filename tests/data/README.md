# Test data

Real-world feature models used by `tests/test_featuremodel_formats.py`
(unmodified copies, selected from much larger collections):

* `featureide_examples/` -- FeatureIDE XML models from
  [FeatureIDE's example projects](https://github.com/FeatureIDE/FeatureIDE/tree/develop/plugins/de.ovgu.featureide.examples/featureide_examples)
  (`FeatureModels/{BerkeleyDB,E-Shop,GPLsmall}`, `GPL-FH-Java`,
  `ExtendedFeatureModeling/BikeConfigurator`, which carries attributes).
  FeatureIDE is licensed under LGPL-3.0.
* `benchmark/` -- models from the
  [SoftVarE feature-model benchmark](https://github.com/SoftVarE-Group/feature-model-benchmark)
  (`feature_models/original/...`, MIT license). Despite the `.xml` extension, most
  of them are **SXFM** (S.P.L.O.T.) files; `Tankwar` is FeatureIDE XML.

The UVL model `examples/automotive01.uvl` is the starting point of one more
round trip. `multicloud` is deliberately not included, see `upstream-bugs.md`.
