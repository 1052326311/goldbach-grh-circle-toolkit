"""Regression coverage for the locale API available in supported Python 3.10."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import windows_env_probe


class Python310LocaleTests(unittest.TestCase):
    def test_missing_getencoding_uses_non_mutating_fallback(self):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(windows_env_probe.locale, "getencoding", None, create=True), \
                mock.patch.object(windows_env_probe.locale, "getpreferredencoding", return_value="utf-8") as fallback:
            report = windows_env_probe.probe(env={}, home=Path(tmp), which=lambda _: None)
        fallback.assert_called_once_with(False)
        encoding = next(c for c in report["checks"] if c["id"] == "encoding")
        self.assertTrue(encoding["ok"])

    def test_explicit_encoding_does_not_query_locale(self):
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(windows_env_probe.locale, "getencoding", None, create=True), \
                mock.patch.object(windows_env_probe.locale, "getpreferredencoding", side_effect=AssertionError):
            report = windows_env_probe.probe(env={}, home=Path(tmp), which=lambda _: None, encoding="utf-8")
        self.assertTrue(next(c for c in report["checks"] if c["id"] == "encoding")["ok"])
